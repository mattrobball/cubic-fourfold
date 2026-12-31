module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_source_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.functor_map_source_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedCotangent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism

@[expose] public noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option hygiene false in
set_option quotPrecheck false in
local notation "Modules" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))

local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

local notation "BaseChanged" p:max h:max => twoFibreProductStack p h

set_option hygiene false in
set_option quotPrecheck false in
local notation "Projection" p:max h:max T:max =>
  (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h :
    StackInGroupoids.Hom (BaseChanged p h) (schemeStack T))

set_option backward.isDefEq.respectTransparency false in
/-- Identify the Čech test complex with the small-étale derived pullback of the
relative cotangent object, compatibly with its map to the base-changed complex. -/
@[blueprint "bf_square_zero_cotangent_model"]
theorem bfSquareZeroCotangentModel
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    {T T' : Scheme.{u}} (i : T ⟶ T')
    (p : StackInGroupoids.Hom X S) (hp : HasSeparatedUnramifiedDiagonal p)
    (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h' : (schemeStack T').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (A : RelativeDmCotangentPresentation p)
    (C : RelativeDmCotangentPresentation (X := BaseChanged p h') (S := schemeStack T')
      (Projection p h' T'))
    [HasDerivedCategory.{u + 1} (Modules X)]
    [HasDerivedCategory.{u + 1} (Modules (BaseChanged p h'))]
    [HasDerivedCategory.{u + 1} (Modules (schemeStack T))] :
    let Y := BaseChanged p h'
    let q := Projection p h' T'
    let r : StackInGroupoids.Hom Y X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p h'
    let hY := (squareZeroBaseChange_isDeligneMumford hX.isAlgebraicStack hS p hp h').1
    let t := squareZeroBaseChangedPoint (X := X) (S := S) i p g h' γ
    let F := dmStackDerivedPullback (X := X) (X' := schemeStack T) g hX (SchemeDM T)
    let G := dmStackDerivedPullback (X := Y) (X' := schemeStack T) t.1 hY (SchemeDM T)
    let L := A.cotangentObject hX hS
    let θ := dmEtaleDerivedTwoMorphism (X := X) (Y := schemeStack T) hX (SchemeDM T) t.2.1.symm ≪≫
      dmDerivedPullbackCompIso (X := X) (Y := Y) (Z := schemeStack T) r t.1 hX hY (SchemeDM T)
    let bc := RelativeDmCotangentDescent (X := X) (S := S) (X' := Y) (S' := schemeStack T')
      hX hY hS (SchemeDM T').isAlgebraicStack
      p q r h' (twoFibreProductComm.{u, u + 1} p h') A C
    let m := G.map (bc.val ≫ (dmCotangentPresentationIso (X := Y) (S := schemeStack T') hY (SchemeDM T') q C).inv)
    let K := squareZeroBaseChangedCotangent (X := X) (S := S) hX.isAlgebraicStack hS i p hp g h' γ A C
    ∃ e : F.obj L ≅ K.1, e.hom ≫ K.2 = θ.hom.app L ≫ m := by
  let Y := BaseChanged p h'
  let q := Projection p h' T'
  let r : StackInGroupoids.Hom Y X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p h'
  let hY := (squareZeroBaseChange_isDeligneMumford hX.isAlgebraicStack hS p hp h').1
  let t := squareZeroBaseChangedPoint (X := X) (S := S) i p g h' γ
  let F := dmStackDerivedPullback (X := X) (X' := schemeStack T) g hX (SchemeDM T)
  let G := dmStackDerivedPullback (X := Y) (X' := schemeStack T) t.1 hY (SchemeDM T)
  let L := A.cotangentObject hX hS
  let θ := dmEtaleDerivedTwoMorphism (X := X) (Y := schemeStack T) hX (SchemeDM T)
      t.2.1.symm ≪≫
    dmDerivedPullbackCompIso (X := X) (Y := Y) (Z := schemeStack T)
      r t.1 hX hY (SchemeDM T)
  let bc := RelativeDmCotangentDescent (X := X) (S := S) (X' := Y) (S' := schemeStack T')
      hX hY hS (SchemeDM T').isAlgebraicStack
      p q r h' (twoFibreProductComm.{u, u + 1} p h') A C
  let m := G.map (bc.val ≫
    (dmCotangentPresentationIso (X := Y) (S := schemeStack T') hY (SchemeDM T') q C).inv)
  let K := squareZeroBaseChangedCotangent (X := X) (S := S)
    hX.isAlgebraicStack hS i p hp g h' γ A C
  change ∃ e : F.obj L ≅ K.1, e.hom ≫ K.2 = θ.hom.app L ≫ m
  let k := cotangentPullbackToDmOfSquare (Y := Y) (Z := schemeStack T')
    hX.isAlgebraicStack hS hY (SchemeDM T').isAlgebraicStack p q r h'
    (twoFibreProductComm.{u, u + 1} p h') A C
  obtain ⟨e₀, he₀⟩ := relativeDmCotangentSourceModel
    (X := X) (S := S) (Y := Y) (Z := schemeStack T') hX hS hY
    (SchemeDM T').isAlgebraicStack p q r h' (twoFibreProductComm.{u, u + 1} p h') A C
  let e : F.obj L ≅ K.1 := by
    letI : IsIso (θ.hom.app L) := by infer_instance
    exact asIso (θ.hom.app L) ≪≫ G.mapIso e₀
  have he : e.hom = θ.hom.app L ≫ G.map e₀.hom := by
    simp [e]
  have hK : K.2 = G.map (k.2 ≫
      (dmCotangentPresentationIso (X := Y) (S := schemeStack T')
        hY (SchemeDM T') q C).inv) := by
    rfl
  have hm : m = G.map (bc.val ≫
      (dmCotangentPresentationIso (X := Y) (S := schemeStack T')
        hY (SchemeDM T') q C).inv) := by
    rfl
  have hcomp := functorMapSourceComparison G e₀ k.2 bc.val he₀
    (dmCotangentPresentationIso (X := Y) (S := schemeStack T')
      hY (SchemeDM T') q C).inv
  refine ⟨e, ?_⟩
  rw [he, hK, hm]
  simpa [Category.assoc] using congrArg (fun z => θ.hom.app L ≫ z) hcomp

end HodgeAtoms
