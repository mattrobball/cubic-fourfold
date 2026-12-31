module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.classical_fixed_cotangent_obstruction_map.trivial_descent
import all HodgeAtoms.Nodes.Concepts.classical_fixed_cotangent_obstruction_map.trivial_descent
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.pasting

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {X Y : StackOver S}
variable {f : StackInGroupoids.Hom X.X Y.X}
variable {actX : DmStackGroupAction (S := S) (G := G) X.X X.toBase}
variable {actY : DmStackGroupAction (S := S) (G := G) Y.X Y.toBase}
variable (m : EquivariantDmStackMorphism X.X Y.X X.toBase Y.toBase f actX actY)
variable (hX : IsDeligneMumford X.X) (hY : IsAlgebraicStack Y.X)
variable (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
variable (hGY : IsAlgebraicStack (groupSchemeActionProduct G Y).X)
variable (A : RelativeDmCotangentPresentation f) (B : RelativeDmCotangentPresentation m.onProduct)

set_option quotPrecheck false in
local notation "cProjection" => (RelativeDmCotangentDescent hX hGX hY hGY f m.onProduct
  (groupSchemeActionProjectionPseudofunctor G X) (groupSchemeActionProjectionPseudofunctor G Y)
  (eqToIso m.onProduct_snd.symm) A B).val
set_option quotPrecheck false in
local notation "cAction" => (RelativeDmCotangentDescent hX hGX hY hGY f m.onProduct
  actX.smul actY.smul (eqToIso m.smul_hom) A B).val

/-- If both actions are projections, the cotangent linearization is inverse to
the identification of action and projection pullbacks. -/
theorem dmCotangentTorusLinearization_trivial (hf : Flat G.hom)
    (ex : actX.smul = groupSchemeActionProjectionPseudofunctor G X)
    (ey : actY.smul = groupSchemeActionProjectionPseudofunctor G Y) :
    dmCotangentTorusLinearization m hX hY hGX hGY A B hf ≪≫
      dmStackDerivedPullbackEqualityAppIso actX.smul _ ex hX hGX (A.cotangentObject hX hY) =
        Iso.refl _ := by
  have hp : IsIso cProjection := (dmCotangentActionSquareIsos m hX hY hGX hGY A B hf).1
  have hb : cAction = _ := relativeDmCotangentDescent_congr hX hGX hY hGY
    (f := f) (f' := m.onProduct) ex ey m.smul_hom m.onProduct_snd.symm A B
  apply Iso.ext
  apply (cancel_mono cProjection).mp
  rw [Iso.trans_hom, Category.assoc, ← hb, dmCotangentTorusLinearization_hom_comp,
    Iso.refl_hom, Category.id_comp]

/-- For the trivial torus action, identifying action and projection pullbacks
turns the relative cotangent linearization into the identity. -/
theorem cotangentTrivialDescent_aut {S : Scheme.{u}} (r : ℕ)
    (F : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hF : IsDeligneMumford (StackOver.ofSlice F.val F.property.1 F.property.2).X)
    (C : RelativeDmCotangentPresentation (StackOver.ofSlice F.val F.property.1 F.property.2).toBase) :
    trivialActionDescentAut r F hF
      (C.cotangentObject hF (Stack.schemeStack_isDeligneMumford S).isAlgebraicStack)
      (cotangentTrivialDescent r F hF C) = Iso.refl _ := by
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let X := StackOver.ofSlice F.val F.property.1 F.property.2
  let Y : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
  let m := trivialCotangentEquivariantMorphism r F
  let B := trivialCotangentProductPresentation r F hF
  have hY := Stack.schemeStack_isDeligneMumford S
  have hTX := groupSchemeActionProduct_isDeligneMumford T X hF
  have hTY := (groupSchemeActionProduct_isDeligneMumford T Y hY).isAlgebraicStack
  have hf := splitTorusOver_flat S (ULift.{u} (Fin r))
  have hd := (dmCotangentTorusLinearizationLaws (X := X) (Y := Y)
    m hF hY.isAlgebraicStack hTX hTY C B hf
    (groupSchemeActionTriple_isDeligneMumford T X hF)).choose_spec
  have he := dmCotangentTorusLinearization_trivial (X := X) (Y := Y)
    m hF hY.isAlgebraicStack hTX hTY C B hf
    (trivialDmStackGroupAction_smul_eq_proj T F)
    (trivialSchemeStackGroupAction_smul_eq_proj (G := T.X))
  rw [trivialActionDescentAut_def]
  dsimp only [cotangentTrivialDescent]
  rw [hd]
  exact he

end HodgeAtoms
