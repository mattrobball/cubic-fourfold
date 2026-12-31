module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalBaseChange
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.pull
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_base_change_pasting
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.pullback_comparison
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.pasted_cell
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc

/-!
# Comparison of two conormal base changes

Let `F ⟶ X` and `E ⟶ D` be morphisms of Deligne-Mumford stacks and let `p` and `a` be two maps of
squares from the second to the first. A map between the two pullbacks of the conormal module of `F`
in `X` that is compatible with the two base-change maps satisfies the unit and the cocycle identity.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

private theorem vcomp_assoc {A B C D : StackInGroupoids.{u}} (a : StackInGroupoids.Hom A B)
    (b : StackInGroupoids.Hom B C) (c : StackInGroupoids.Hom C D) :
    (a ≫ₛ b) ≫ₛ c = a ≫ₛ (b ≫ₛ c) :=
  Category.assoc (obj := StackInGroupoids.{u}) a b c

/-- Two squares that commute on the nose paste to a square that commutes on the nose. -/
private theorem square_comp {F X E D T T₀ : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {j : StackInGroupoids.Hom E D} {k : StackInGroupoids.Hom T T₀}
    {p : StackInGroupoids.Hom E F} {p₀ : StackInGroupoids.Hom D X}
    {m : StackInGroupoids.Hom T E} {m₀ : StackInGroupoids.Hom T₀ D}
    (hp : p ≫ₛ i = j ≫ₛ p₀) (hm : m ≫ₛ j = k ≫ₛ m₀) :
    (m ≫ₛ p) ≫ₛ i = k ≫ₛ (m₀ ≫ₛ p₀) :=
  (vcomp_assoc _ _ _).trans ((congrArg (m ≫ₛ ·) hp).trans ((vcomp_assoc _ _ _).symm.trans
    ((congrArg (· ≫ₛ p₀) hm).trans (vcomp_assoc _ _ _))))

variable {F X E D T T₀ : StackInGroupoids.{u}} (hF : IsDeligneMumford F)
  (hX : IsDeligneMumford X) (hE : IsDeligneMumford E) (hD : IsDeligneMumford D)
  (hT : IsDeligneMumford T) (hT₀ : IsDeligneMumford T₀)
  {i : StackInGroupoids.Hom F X} {j : StackInGroupoids.Hom E D} {k : StackInGroupoids.Hom T T₀}

/-- Pasting law for the conormal base change of squares that commute on the nose. -/
theorem dmConormalBaseChange_comp_eqToIso
    {p : StackInGroupoids.Hom E F} {p₀ : StackInGroupoids.Hom D X}
    {m : StackInGroupoids.Hom T E} {m₀ : StackInGroupoids.Hom T₀ D}
    (hp : p ≫ₛ i = j ≫ₛ p₀) (hm : m ≫ₛ j = k ≫ₛ m₀)
    (h : (m ≫ₛ p) ≫ₛ i = k ≫ₛ (m₀ ≫ₛ p₀)) :
    (dmModulePullbackComp m p hT hE hF).inv.app (dmConormalModule i hX hF) ≫
        (dmModulePullback m hE hT).map (dmConormalBaseChange hF hX hE hD i p₀ p j (eqToIso hp)) ≫
        dmConormalBaseChange hE hD hT hT₀ j m₀ m k (eqToIso hm) =
      dmConormalBaseChange hF hX hT hT₀ i (m₀ ≫ₛ p₀) (m ≫ₛ p) k (eqToIso h) :=
  (dmConormalBaseChange_comp hF hX hE hD hT hT₀ i p₀ p j m₀ m k (eqToIso hp) (eqToIso hm)).trans
    (congrArg (fun c => dmConormalBaseChange hF hX hT hT₀ i (m₀ ≫ₛ p₀) (m ≫ₛ p) k c)
      (pastedCell_eqToIso hp hm h))

/-- The conormal base change of a square that commutes on the nose depends only on the square. -/
theorem dmConormalBaseChange_heq
    {p q : StackInGroupoids.Hom E F} {p₀ q₀ : StackInGroupoids.Hom D X}
    (hp : p ≫ₛ i = j ≫ₛ p₀) (hq : q ≫ₛ i = j ≫ₛ q₀) (e : p = q) (e₀ : p₀ = q₀) :
    HEq (dmConormalBaseChange hF hX hE hD i p₀ p j (eqToIso hp))
      (dmConormalBaseChange hF hX hE hD i q₀ q j (eqToIso hq)) := by
  subst e e₀
  exact HEq.rfl

/-- The pullback of a map compatible with two base-change maps is compatible with the base-change
maps of the pasted squares. -/
private theorem pullbackHom_comp_baseChange
    {p a : StackInGroupoids.Hom E F} {p₀ a₀ : StackInGroupoids.Hom D X}
    {m : StackInGroupoids.Hom T E} {m₀ : StackInGroupoids.Hom T₀ D}
    (hp : p ≫ₛ i = j ≫ₛ p₀) (ha : a ≫ₛ i = j ≫ₛ a₀) (hm : m ≫ₛ j = k ≫ₛ m₀)
    (θ : (dmModulePullback a hF hE).obj (dmConormalModule i hX hF) ⟶
      (dmModulePullback p hF hE).obj (dmConormalModule i hX hF))
    (hθ : θ ≫ dmConormalBaseChange hF hX hE hD i p₀ p j (eqToIso hp) =
      dmConormalBaseChange hF hX hE hD i a₀ a j (eqToIso ha)) :
    dmModulePullbackHom m hT hE hF θ ≫
        dmConormalBaseChange hF hX hT hT₀ i (m₀ ≫ₛ p₀) (m ≫ₛ p) k (eqToIso (square_comp hp hm)) =
      dmConormalBaseChange hF hX hT hT₀ i (m₀ ≫ₛ a₀) (m ≫ₛ a) k (eqToIso (square_comp ha hm)) :=
  (congrArg (dmModulePullbackHom m hT hE hF θ ≫ ·)
    (dmConormalBaseChange_comp_eqToIso hF hX hE hD hT hT₀ hp hm (square_comp hp hm)).symm).trans
    ((dmModulePullbackHom_comp_composite hT hE hF m _ _ θ hθ _).trans
      (dmConormalBaseChange_comp_eqToIso hF hX hE hD hT hT₀ ha hm (square_comp ha hm)))

/-- A map between two pullbacks of a conormal module that is compatible with the base-change maps
pulls back to the identity along a common section. -/
theorem dmConormalComparison_unit
    {p a : StackInGroupoids.Hom E F} {p₀ a₀ : StackInGroupoids.Hom D X}
    (hp : p ≫ₛ i = j ≫ₛ p₀) (ha : a ≫ₛ i = j ≫ₛ a₀)
    {w : StackInGroupoids.Hom F E} {w₀ : StackInGroupoids.Hom X D} (hw : w ≫ₛ j = i ≫ₛ w₀)
    (hwp : w ≫ₛ p = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor)
    (hwa : w ≫ₛ a = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor)
    (hwp₀ : w₀ ≫ₛ p₀ = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (hwa₀ : w₀ ≫ₛ a₀ = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (h1 : Pseudofunctor.StrongTrans.id F.toSchPseudofunctor ≫ₛ i =
      i ≫ₛ Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    [Mono (dmConormalBaseChange hF hX hF hX i (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.id F.toSchPseudofunctor) i (eqToIso h1))]
    (θ : (dmModulePullback p hF hE).obj (dmConormalModule i hX hF) ⟶
      (dmModulePullback a hF hE).obj (dmConormalModule i hX hF))
    (hθ : θ ≫ dmConormalBaseChange hF hX hE hD i a₀ a j (eqToIso ha) =
      dmConormalBaseChange hF hX hE hD i p₀ p j (eqToIso hp)) :
    HEq (dmModulePullbackHom w hF hE hF θ)
      (𝟙 ((dmModulePullback (Pseudofunctor.StrongTrans.id F.toSchPseudofunctor) hF hF).obj
        (dmConormalModule i hX hF))) :=
  heq_id_of_mono
    (pullbackHom_comp_baseChange hF hX hE hD hF hX ha hp hw θ hθ)
    (congrArg (fun q => (dmModulePullback q hF hF).obj (dmConormalModule i hX hF)) hwp)
    (congrArg (fun q => (dmModulePullback q hF hF).obj (dmConormalModule i hX hF)) hwa)
    (dmConormalBaseChange_heq hF hX hF hX _ h1 hwp hwp₀)
    (dmConormalBaseChange_heq hF hX hF hX _ h1 hwa hwa₀)

/-- A map between two pullbacks of a conormal module that is compatible with the base-change maps
satisfies the cocycle identity along three maps of squares. -/
theorem dmConormalComparison_cocycle
    {p a : StackInGroupoids.Hom E F} {p₀ a₀ : StackInGroupoids.Hom D X}
    (hp : p ≫ₛ i = j ≫ₛ p₀) (ha : a ≫ₛ i = j ≫ₛ a₀)
    {m b r : StackInGroupoids.Hom T E} {m₀ b₀ r₀ : StackInGroupoids.Hom T₀ D}
    (hm : m ≫ₛ j = k ≫ₛ m₀) (hb : b ≫ₛ j = k ≫ₛ b₀) (hr : r ≫ₛ j = k ≫ₛ r₀)
    (c₁ : m ≫ₛ p = r ≫ₛ p) (c₂ : m ≫ₛ a = b ≫ₛ a) (c₃ : b ≫ₛ p = r ≫ₛ a)
    (d₁ : m₀ ≫ₛ p₀ = r₀ ≫ₛ p₀) (d₂ : m₀ ≫ₛ a₀ = b₀ ≫ₛ a₀) (d₃ : b₀ ≫ₛ p₀ = r₀ ≫ₛ a₀)
    (h : (r ≫ₛ p) ≫ₛ i = k ≫ₛ (r₀ ≫ₛ p₀))
    [Mono (dmConormalBaseChange hF hX hT hT₀ i (r₀ ≫ₛ p₀) (r ≫ₛ p) k (eqToIso h))]
    (θ : (dmModulePullback a hF hE).obj (dmConormalModule i hX hF) ⟶
      (dmModulePullback p hF hE).obj (dmConormalModule i hX hF))
    (hθ : θ ≫ dmConormalBaseChange hF hX hE hD i p₀ p j (eqToIso hp) =
      dmConormalBaseChange hF hX hE hD i a₀ a j (eqToIso ha)) :
    HEq (dmModulePullbackHom m hT hE hF θ)
      (dmModulePullbackHom b hT hE hF θ ≫
        eqToHom (congrArg (fun q => (dmModulePullback q hF hT).obj (dmConormalModule i hX hF)) c₃) ≫
          dmModulePullbackHom r hT hE hF θ) :=
  cocycle_of_mono
    (pullbackHom_comp_baseChange hF hX hE hD hT hT₀ hp ha hm θ hθ)
    (pullbackHom_comp_baseChange hF hX hE hD hT hT₀ hp ha hb θ hθ)
    (pullbackHom_comp_baseChange hF hX hE hD hT hT₀ hp ha hr θ hθ)
    (congrArg (fun q => (dmModulePullback q hF hT).obj (dmConormalModule i hX hF)) c₂)
    (congrArg (fun q => (dmModulePullback q hF hT).obj (dmConormalModule i hX hF)) c₁) _
    (dmConormalBaseChange_heq hF hX hT hT₀ _ _ c₂ d₂)
    (dmConormalBaseChange_heq hF hX hT hT₀ _ _ c₁ d₁)
    (dmConormalBaseChange_heq hF hX hT hT₀ _ _ c₃ d₃)

end HodgeAtoms
