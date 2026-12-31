module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.cotensor
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_flat

public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti (ComoduleCat)

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- A natural linearization on a functor of vector spaces commuting with a coaction induces a stack linearization on each associated comodule equalizer. -/
theorem frameCoactionLinearized
    {K : Type} [Field K] {T : Over (Spec (CommRingCat.of K))} [GrpObj T]
    {Y : StackInGroupoids.{0}} {r : StackInGroupoids.Hom Y (schemeStack (Spec (CommRingCat.of K)))} (hM : IsDeligneMumford Y)
    (act : DmStackGroupAction (G := T) Y r)
    (hP : IsDeligneMumford (groupSchemeActionProduct T ⟨Y,r⟩).X)
    (hD : IsDeligneMumford (tripDom (G := T) r))
    {H : Type} [AddCommMonoid H] [Module K H] [Coalgebra K H]
    (N : ModuleCat.{0} K ⥤ SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))) :
    letI : AddCommGroup H := Module.addCommMonoidToAddCommGroup K
    let U := forget₂ (ComoduleCat.{0,0,0} K H) (ModuleCat.{0} K)
    let R := tensorRight (ModuleCat.of K H)
    let L := DmStackModuleLinearization (Spec (CommRingCat.of K)) T hM act hP hD
    let P := dmModulePullback (groupSchemeActionProjectionPseudofunctor T ⟨Y,r⟩) hM hP
    let A := dmModulePullback act.smul hM hP
    ∀ (δ : N ⟶ R ⋙ N) (l : ∀ V, L (N.obj V)),
      (∀ {V W} (g : V ⟶ W), P.map (N.map g) ≫ (l W).lin.hom =
        (l V).lin.hom ≫ A.map (N.map g)) →
      (∀ V, P.map (δ.app V) ≫ (l (R.obj V)).lin.hom =
        (l V).lin.hom ≫ A.map (δ.app V)) →
      let f : U ⋙ N ⟶ U ⋙ R ⋙ N :=
        Functor.whiskerRight (comoduleCoactionTransformation K H) N
      let F := equalizer f (Functor.whiskerLeft U δ)
      ∀ W : ComoduleCat.{0,0,0} K H, Nonempty (L (F.obj W)) := by
  let : AddCommGroup H := Module.addCommMonoidToAddCommGroup K
  intro U R L P A δ l hn he f F W
  exact dmLinearizedFunctorEqualizer hM act hP hD f (Functor.whiskerLeft U δ) W
    (l (U.obj W)) (l (R.obj (U.obj W)))
    (hn ((comoduleCoactionTransformation K H).app W)) (he (U.obj W))

end HodgeAtoms
