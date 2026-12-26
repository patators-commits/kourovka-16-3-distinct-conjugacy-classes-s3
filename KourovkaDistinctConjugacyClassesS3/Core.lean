module

public import KourovkaDistinctConjugacyClassesS3.Defs
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open Finset

open scoped Classical

namespace Markel

variable {G : Type*} [Group G]

local notation "κ" => ConjClasses.mk

def twist (a x : G) : G := a * x * a⁻¹

lemma twist_one (x : G) : twist 1 x = x := by
  simp [twist]

lemma twist_mul (a b x : G) :
    twist (a * b) x = twist a (twist b x) := by
  simp [twist, mul_assoc]

lemma twist_inv (a x : G) :
    twist a x⁻¹ = (twist a x)⁻¹ := by
  simp [twist, mul_assoc]

lemma class_eq (x y : G) :
    κ x = κ y ↔ IsConj x y := by
  first
  | exact ConjClasses.mk_eq_mk_iff_isConj
  | exact Quotient.eq
  | exact ⟨Quotient.exact, Quotient.sound⟩

lemma orbit {x y : G} :
    κ y = κ x ↔ ∃ a : G, twist a x = y := by
  rw [eq_comm, class_eq]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a.val, ?_⟩
    unfold twist
    exact mul_inv_eq_iff_eq_mul.mpr ha
  · rintro ⟨a, ha⟩
    let u : Gˣ := ⟨a, a⁻¹, mul_inv_cancel a, inv_mul_cancel a⟩
    refine ⟨u, ?_⟩
    change a * x = y * a
    exact mul_inv_eq_iff_eq_mul.mp ha

lemma one_class (x : G) : κ x = κ (1 : G) ↔ x = 1 := by
  rw [orbit]
  constructor
  · rintro ⟨a, ha⟩
    simpa [twist] using ha.symm
  · rintro rfl
    exact ⟨1, twist_one 1⟩

lemma fiber_card (x : G) :
    conjClassCard (κ x) = Nat.card {y : G // κ y = κ x} := by
  unfold conjClassCard
  exact Nat.card_congr
    { toFun := fun y => ⟨y.val, by
        first
        | exact ConjClasses.mem_carrier_iff_mk_eq.mp y.property
        | exact (class_eq _ _).mpr y.property.symm⟩
      invFun := fun y => ⟨y.val, by
        first
        | exact ConjClasses.mem_carrier_iff_mk_eq.mpr y.property
        | exact ((class_eq _ _).mp y.property).symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem conjClassCard_mk_inv (x : G) :
    conjClassCard (κ x⁻¹) = conjClassCard (κ x) := by
  have hi {u v : G} (h : κ v = κ u) : κ v⁻¹ = κ u⁻¹ := by
    obtain ⟨a, rfl⟩ := orbit.mp h
    exact orbit.mpr ⟨a, twist_inv a u⟩
  rw [fiber_card, fiber_card]
  symm
  exact Nat.card_congr
    { toFun := fun y => ⟨y.val⁻¹, hi y.property⟩
      invFun := fun y => ⟨y.val⁻¹, by
        simpa only [inv_inv] using hi y.property⟩
      left_inv := fun y => Subtype.ext (inv_inv y.val)
      right_inv := fun y => Subtype.ext (inv_inv y.val) }

variable [Fintype G]

theorem universal_reality (h : HasDistinctConjClassSizes G) (x : G) :
    IsConj x x⁻¹ :=
  (class_eq x x⁻¹).mp (h (conjClassCard_mk_inv x).symm)

def block (x : G) : Finset G :=
  univ.filter fun y => κ y = κ x

def fixers (x : G) : Finset G :=
  univ.filter fun a => twist a x = x

lemma mem_block {x y : G} :
    y ∈ block x ↔ κ y = κ x := by
  simp [block]

lemma mem_fixers {x a : G} :
    a ∈ fixers x ↔ twist a x = x := by
  simp [fixers]

lemma block_card (x : G) :
    (block x).card = conjClassCard (κ x) := by
  rw [fiber_card, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun y => ⟨y.val, mem_block.mp y.property⟩
      invFun := fun y => ⟨y.val, mem_block.mpr y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma central_block (x : G) (hx : x ∈ Subgroup.center G) :
    block x = {x} := by
  ext y
  rw [mem_block, mem_singleton, orbit]
  constructor
  · rintro ⟨a, rfl⟩
    unfold twist
    apply mul_inv_eq_iff_eq_mul.mpr
    first
    | exact Subgroup.mem_center_iff.mp hx a
    | exact (Subgroup.mem_center_iff.mp hx a).symm
  · rintro rfl
    exact ⟨1, twist_one _⟩

theorem trivial_center (h : HasDistinctConjClassSizes G) :
    Subgroup.center G = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  rw [Subgroup.mem_bot, ← one_class]
  apply h
  rw [← block_card, ← block_card, central_block x hx,
    central_block 1 (Subgroup.one_mem _)]
  simp

theorem commutative_subsingleton (h : HasDistinctConjClassSizes G)
    (hc : ∀ x y : G, x * y = y * x) : Subsingleton G := by
  have he (x : G) : x = 1 := by
    have hx : x ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro y
      exact hc _ _
    rwa [trivial_center h, Subgroup.mem_bot] at hx
  exact ⟨fun x y => (he x).trans (he y).symm⟩

lemma center_obstruction (h : HasDistinctConjClassSizes G)
    (hz : Nontrivial (Subgroup.center G)) : False := by
  have he : ∀ x : G, x ∈ Subgroup.center G → x = 1 := by
    rw [trivial_center h]
    simp
  rcases hz with ⟨⟨x, y, hxy⟩⟩
  exact hxy (Subtype.ext ((he _ x.property).trans (he _ y.property).symm))

theorem not_nilpotent [Nontrivial G] (h : HasDistinctConjClassSizes G) :
    ¬ Group.IsNilpotent G := by
  intro hn
  letI : Group.IsNilpotent G := hn
  first
  | exact Group.IsNilpotent.center_ne_bot G (trivial_center h)
  | exact Group.IsNilpotent.center_ne_bot (trivial_center h)
  | apply center_obstruction h
    first
    | infer_instance
    | exact Group.IsNilpotent.center_nontrivial G
    | exact Group.IsNilpotent.center_nontrivial
    | exact Group.nontrivial_center_of_nilpotent G
    | exact?

theorem not_pGroup [Nontrivial G] (h : HasDistinctConjClassSizes G)
    (p : ℕ) [Fact p.Prime] : ¬ IsPGroup p G := by
  intro hp
  first
  | exact not_nilpotent h hp.isNilpotent
  | apply center_obstruction h
    first
    | exact hp.center_nontrivial
    | exact IsPGroup.center_nontrivial hp
    | exact?

theorem odd_subsingleton (h : HasDistinctConjClassSizes G)
    (ho : Odd (Fintype.card G)) : Subsingleton G := by
  obtain ⟨k, hk⟩ := ho
  have hp (a : G) : a * (a ^ 2) ^ k = 1 := by
    rw [← pow_mul, ← pow_succ', ← hk]
    exact pow_card_eq_one
  have he (x : G) : x = 1 := by
    obtain ⟨a, ha⟩ := orbit.mp ((class_eq x x⁻¹).mpr
      (universal_reality h x)).symm
    have h2 : twist (a ^ 2) x = x := by
      rw [pow_two, twist_mul, ha, twist_inv, ha, inv_inv]
    have hf (j : ℕ) : twist ((a ^ 2) ^ j) x = x := by
      induction j with
      | zero => rw [pow_zero, twist_one]
      | succ j ih => rw [pow_succ, twist_mul, h2, ih]
    have hi : x = x⁻¹ := by
      calc
        x = twist (a * (a ^ 2) ^ k) x := by rw [hp, twist_one]
        _ = x⁻¹ := by rw [twist_mul, hf, ha]
    have hs : x ^ 2 = 1 := by
      rw [pow_two]
      calc
        x * x = x * x⁻¹ := congrArg (fun z => x * z) hi
        _ = 1 := mul_inv_cancel x
    simpa [hs] using hp x
  exact ⟨fun x y => (he x).trans (he y).symm⟩

theorem not_odd_card [Nontrivial G] (h : HasDistinctConjClassSizes G) :
    ¬ Odd (Fintype.card G) := by
  intro ho
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  exact hx ((odd_subsingleton h ho).elim x 1)

lemma mass (x : G) :
    Fintype.card G = (block x).card * (fixers x).card := by
  let f : G → ↥(block x) :=
    fun a => ⟨twist a x, mem_block.mpr (orbit.mpr ⟨a, rfl⟩)⟩
  have ex (y : ↥(block x)) : ∃ a : G, twist a x = y.val :=
    orbit.mp (mem_block.mp y.property)
  let r : ↥(block x) → G := fun y => Classical.choose (ex y)
  have hr (y : ↥(block x)) : twist (r y) x = y.val :=
    Classical.choose_spec (ex y)
  let e : G ≃ ↥(block x) × ↥(fixers x) :=
    { toFun := fun a => (f a, ⟨(r (f a))⁻¹ * a, by
        rw [mem_fixers, twist_mul]
        calc
          twist (r (f a))⁻¹ (twist a x) =
              twist (r (f a))⁻¹ (twist (r (f a)) x) :=
            congrArg (twist (r (f a))⁻¹) (hr (f a)).symm
          _ = x := by rw [← twist_mul, inv_mul_cancel, twist_one]⟩)
      invFun := fun z => r z.1 * z.2.val
      left_inv := by
        intro a
        change r (f a) * ((r (f a))⁻¹ * a) = a
        rw [← mul_assoc, mul_inv_cancel, one_mul]
      right_inv := by
        rintro ⟨y, b⟩
        have hy : f (r y * b.val) = y := by
          apply Subtype.ext
          change twist (r y * b.val) x = y.val
          rw [twist_mul, mem_fixers.mp b.property, hr]
        apply Prod.ext
        · exact hy
        · apply Subtype.ext
          change (r (f (r y * b.val)))⁻¹ * (r y * b.val) = b.val
          rw [hy, ← mul_assoc, inv_mul_cancel, one_mul] }
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_congr e

lemma arithmetic (n : ℕ) (S : Finset ℕ) (hn : 1 < n)
    (hu : n ≤ 12) (hs : (∑ d ∈ S, d) = n)
    (hd : ∀ d ∈ S, 0 < d ∧ d < n ∧ d ∣ n) :
    (n = 6 ∨ n = 12) ∧ n / 2 ∈ S := by
  by_contra hb
  let T := (range n).filter fun d =>
    d ∣ n ∧ ¬ ((n = 6 ∨ n = 12) ∧ d = n / 2)
  have sub : S ⊆ T := by
    intro d h
    obtain ⟨_, hlt, hdiv⟩ := hd d h
    refine mem_filter.mpr ⟨mem_range.mpr hlt, hdiv, ?_⟩
    rintro ⟨he, rfl⟩
    exact hb ⟨he, h⟩
  have hle : (∑ d ∈ S, d) ≤ ∑ d ∈ T, d :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  have hlt : (∑ d ∈ T, d) < n := by
    dsimp [T]
    interval_cases n <;> decide
  omega

lemma action_iso (K : Finset G) (hk : K.card = 3)
    (hn : Fintype.card G = 6)
    (stable : ∀ a u : G, u ∈ K → twist a u ∈ K)
    (rigid : ∀ u ∈ K, ∀ a : G, a ≠ 1 → twist a u = u → a = u) :
    Nonempty (G ≃* Equiv.Perm (Fin 3)) := by
  let e : ↥K ≃ Fin 3 := Fintype.equivFinOfCardEq (by
    simpa only [Fintype.card_coe] using hk)
  let A (a : G) (u : ↥K) : ↥K :=
    ⟨twist a u.val, stable a u.val u.property⟩
  have A1 (u : ↥K) : A 1 u = u := Subtype.ext (twist_one u.val)
  have Am (a b : G) (u : ↥K) : A (a * b) u = A a (A b u) :=
    Subtype.ext (twist_mul a b u.val)
  let f : G →* Equiv.Perm (Fin 3) :=
    { toFun := fun a =>
        { toFun := fun i => e (A a (e.symm i))
          invFun := fun i => e (A a⁻¹ (e.symm i))
          left_inv := by
            intro i
            simp only [e.symm_apply_apply, ← Am, inv_mul_cancel, A1,
              e.apply_symm_apply]
          right_inv := by
            intro i
            simp only [e.symm_apply_apply, ← Am, mul_inv_cancel, A1,
              e.apply_symm_apply] }
      map_one' := by
        apply Equiv.ext
        intro i
        change e (A 1 (e.symm i)) = i
        rw [A1, e.apply_symm_apply]
      map_mul' := by
        intro a b
        apply Equiv.ext
        intro i
        change e (A (a * b) (e.symm i)) =
          e (A a (e.symm (e (A b (e.symm i)))))
        rw [Am, e.symm_apply_apply] }
  have inj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hn1 : b⁻¹ * a ≠ 1 := by
      intro he
      apply hne
      calc
        a = b * (b⁻¹ * a) := by group
        _ = b := by rw [he, mul_one]
    have sub : K ⊆ {b⁻¹ * a} := by
      intro x hx
      let u : ↥K := ⟨x, hx⟩
      have ha : A a u = A b u := by
        apply e.injective
        have hh := congrArg (fun p : Equiv.Perm (Fin 3) => p (e u)) hab
        change e (A a (e.symm (e u))) = e (A b (e.symm (e u))) at hh
        simpa only [e.symm_apply_apply] using hh
      have he : A (b⁻¹ * a) u = u := by
        rw [Am, ha, ← Am, inv_mul_cancel, A1]
      exact mem_singleton.mpr
        (rigid x hx _ hn1 (congrArg Subtype.val he)).symm
    have hc := card_le_card sub
    rw [hk, card_singleton] at hc
    omega
  have hc : Fintype.card G = Fintype.card (Equiv.Perm (Fin 3)) := by
    rw [hn, Fintype.card_perm, Fintype.card_fin]
    decide
  exact ⟨MulEquiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, hc⟩)⟩

lemma half_class (x : G)
    (hn : Fintype.card G = 6 ∨ Fintype.card G = 12)
    (hk : (block x).card = Fintype.card G / 2) :
    (∀ u ∈ block x, ∀ a : G, a ≠ 1 → twist a u = u → a = u) ∧
    (∀ y : G, y ∉ block x → (block y).card ≤ 2) := by
  let K := block x
  have hsize : K.card = Fintype.card G / 2 := hk
  have hlarge : 2 < K.card := by omega
  have same (u : G) (hu : u ∈ K) : block u = K := by
    have he := mem_block.mp hu
    ext z
    change z ∈ block u ↔ z ∈ block x
    rw [mem_block, mem_block, he]
  have nonid (u : G) (hu : u ∈ K) : u ≠ 1 := by
    intro he
    subst u
    have hb := same 1 hu
    rw [central_block 1 (Subgroup.one_mem _)] at hb
    have hc := congrArg Finset.card hb
    rw [card_singleton] at hc
    omega
  have rigid (u : G) (hu : u ∈ K) (a : G)
      (ha : a ≠ 1) (hf : twist a u = u) : a = u := by
    have hm := mass u
    rw [same u hu] at hm
    have hc : (fixers u).card = 2 := by
      rcases hn with h6 | h12
      · have ht : K.card = 3 := by omega
        rw [ht] at hm
        omega
      · have ht : K.card = 6 := by omega
        rw [ht] at hm
        omega
    have hsub : ({u, 1} : Finset G) ⊆ fixers u := by
      intro z hz
      rw [mem_insert, mem_singleton] at hz
      rw [mem_fixers]
      rcases hz with rfl | rfl
      · simp [twist, mul_assoc]
      · exact twist_one u
    have he : ({u, 1} : Finset G) = fixers u := by
      apply eq_of_subset_of_card_le hsub
      first
      | exact hc.le.trans (card_pair (nonid u hu)).ge
      | rw [hc, card_insert_of_notMem (by simpa using nonid u hu),
          card_singleton]
    have ham : a ∈ ({u, 1} : Finset G) := by
      rw [he]
      exact mem_fixers.mpr hf
    rw [mem_insert, mem_singleton] at ham
    exact ham.resolve_right ha
  have inv (u : G) (hu : u ∈ K) : u⁻¹ = u := by
    apply rigid u hu
    · simpa using nonid u hu
    · simp [twist]
  have sq (u : G) (hu : u ∈ K) : u * u = 1 := by
    calc
      u * u = u * u⁻¹ := congrArg (fun z => u * z) (inv u hu).symm
      _ = 1 := mul_inv_cancel u
  have outside (u : G) (hu : u ∈ K) (v : G) (hv : v ∈ K) :
      u * v ∉ K := by
    intro hw
    have hc : u * v = v * u := by
      calc
        u * v = (u * v)⁻¹ := (inv _ hw).symm
        _ = v * u := by rw [mul_inv_rev, inv u hu, inv v hv]
    have he : u = v :=
      rigid v hv u (nonid u hu) (mul_inv_eq_iff_eq_mul.mpr hc)
    have ho : u * v = 1 := by rw [← he, sq u hu]
    exact nonid _ hw ho
  have cover (u : G) (hu : u ∈ K) :
      K.image (fun v => u * v) = univ \ K := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
      exact mem_sdiff.mpr ⟨mem_univ _, outside u hu v hv⟩
    · have hi : Function.Injective (fun v : G => u * v) :=
        fun _ _ he => mul_left_cancel he
      rw [card_image_of_injective _ hi,
        card_sdiff_of_subset (subset_univ K), card_univ]
      omega
  have reverse (u : G) (hu : u ∈ K) (y : G) (hy : y ∉ K) :
      twist u y = y⁻¹ := by
    have hm : y ∈ K.image (fun v => u * v) := by
      rw [cover u hu]
      exact mem_sdiff.mpr ⟨mem_univ _, hy⟩
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hm
    unfold twist
    rw [← mul_assoc u u v, sq u hu, one_mul,
      mul_inv_rev, inv v hv]
  refine ⟨rigid, ?_⟩
  intro y hy
  have hx : x ∈ K := mem_block.mpr rfl
  have sub : block y ⊆ ({y, y⁻¹} : Finset G) := by
    intro z hz
    obtain ⟨a, rfl⟩ := orbit.mp (mem_block.mp hz)
    rw [mem_insert, mem_singleton]
    by_cases ha : a ∈ K
    · exact Or.inr (reverse a ha y hy)
    · have hm : a ∈ K.image (fun v => x * v) := by
        rw [cover x hx]
        exact mem_sdiff.mpr ⟨mem_univ _, ha⟩
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hm
      left
      rw [twist_mul, reverse v hv y hy, twist_inv,
        reverse x hx y hy, inv_inv]
  calc
    (block y).card ≤ ({y, y⁻¹} : Finset G).card := card_le_card sub
    _ ≤ 2 := by
      first
      | exact card_le_two
      | exact (card_insert_le _ _).trans (by simp)

theorem sym_three_of_card_le_twelve [Nontrivial G]
    (h : HasDistinctConjClassSizes G) (hu : Fintype.card G ≤ 12) :
    Nonempty (G ≃* Equiv.Perm (Fin 3)) := by
  let s := fun x : G => (block x).card
  let S := univ.image s
  have hin (x : G) : s x ∈ S := mem_image_of_mem s (mem_univ x)
  have hf (y x : G) : s y = s x ↔ κ y = κ x := by
    dsimp [s]
    rw [block_card, block_card]
    exact ⟨fun he => h he, fun he => congrArg conjClassCard he⟩
  have hsum : (∑ d ∈ S, d) = Fintype.card G := by
    calc
      (∑ d ∈ S, d) =
          ∑ d ∈ S, ∑ y ∈ univ.filter (fun y => s y = d), (1 : ℕ) := by
        apply sum_congr rfl
        intro d hd
        obtain ⟨x, _, rfl⟩ := mem_image.mp hd
        have he : univ.filter (fun y => s y = s x) = block x := by
          ext y
          simp only [mem_filter, mem_univ, true_and, hf, mem_block]
        rw [he]
        simp [s]
      _ = Fintype.card G := by
        simp_rw [sum_filter]
        rw [sum_comm]
        simp [hin]
  have hd : ∀ d ∈ S, 0 < d ∧ d < Fintype.card G ∧ d ∣ Fintype.card G := by
    intro d hd
    obtain ⟨x, _, rfl⟩ := mem_image.mp hd
    refine ⟨card_pos.mpr ⟨x, mem_block.mpr rfl⟩, ?_,
      ⟨(fixers x).card, mass x⟩⟩
    change (block x).card < Fintype.card G
    by_contra hge
    have he : block x = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_univ]
      exact Nat.le_of_not_gt hge
    have h1 : (1 : G) ∈ block x := by
      rw [he]
      exact mem_univ _
    have hx : x = 1 :=
      (one_class x).mp (mem_block.mp h1).symm
    obtain ⟨z, hz⟩ := exists_ne (1 : G)
    have hm : z ∈ block x := by
      rw [he]
      exact mem_univ _
    exact hz ((one_class z).mp ((mem_block.mp hm).trans
      (congrArg ConjClasses.mk hx)))
  have hn : 1 < Fintype.card G :=
    Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  obtain ⟨horders, hhalf⟩ :=
    arithmetic (Fintype.card G) S hn hu hsum hd
  obtain ⟨x, _, hx⟩ := mem_image.mp hhalf
  have hk : (block x).card = Fintype.card G / 2 := hx
  obtain ⟨rigid, small⟩ := half_class x horders hk
  have h6 : Fintype.card G = 6 := by
    rcases horders with h6 | h12
    · exact h6
    · have sub : S ⊆ ({1, 2, 6} : Finset ℕ) := by
        intro d hd'
        obtain ⟨y, _, rfl⟩ := mem_image.mp hd'
        have hp : 0 < s y := (hd _ (hin y)).1
        rw [mem_insert, mem_insert, mem_singleton]
        by_cases hy : y ∈ block x
        · have he : s y = s x := (hf y x).mpr (mem_block.mp hy)
          have hsx : s x = Fintype.card G / 2 := hx
          omega
        · have hsmall : s y ≤ 2 := small y hy
          omega
      have hle : (∑ d ∈ S, d) ≤
          ∑ d ∈ ({1, 2, 6} : Finset ℕ), d :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
      have he : (∑ d ∈ ({1, 2, 6} : Finset ℕ), d) = 9 := by
        decide
      omega
  have h3 : (block x).card = 3 := by omega
  refine action_iso (block x) h3 h6 ?_ rigid
  intro a u hmem
  exact mem_block.mpr
    ((orbit.mpr ⟨a, rfl⟩).trans (mem_block.mp hmem))

end Markel
