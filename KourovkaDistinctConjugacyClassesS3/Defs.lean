module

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

noncomputable def conjClassCard {G : Type*} [Monoid G]
    (c : ConjClasses G) : ℕ := Nat.card c.carrier

def HasDistinctConjClassSizes (G : Type*) [Group G] [Fintype G] : Prop :=
  Function.Injective (conjClassCard (G := G))

namespace Markel

variable {G : Type*} [Group G]

local notation "κ" => ConjClasses.mk

variable [Fintype G]

end Markel
