module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIso

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

set_option synthInstance.maxSize 512
set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

/-- The descent automorphism `Lp^* K ≅ Lp^* K` on `T ×_S Y` obtained from an
`EquivariantActionGroupoidDescent` for the trivial `T`-action by identifying `action.smul` with
the projection `p : T ×_S Y ⟶ Y`. -/
def trivialActionDescentAut {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (K : DerivedCategory.{u + 1}
      (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X))
    (desc : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y) K
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (groupSchemeActionProduct
        (splitTorusOver S (ULift.{u} (Fin r))).X
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩).X)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (tripDom (S := S) (G := (splitTorusOver S (ULift.{u} (Fin r))).X)
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase))) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let Y' : StackOver S := ⟨YOver.X, YOver.toBase⟩
    let hTY := groupSchemeActionProduct_isDeligneMumford T Y' hY
    let p := groupSchemeActionProjectionPseudofunctor T.X Y'
    (dmStackDerivedPullback p hY hTY).obj K ≅ (dmStackDerivedPullback p hY hTY).obj K := by
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
  let Y' : StackOver S := ⟨YOver.X, YOver.toBase⟩
  let hTY := private_decl% (groupSchemeActionProduct_isDeligneMumford T Y' hY)
  let p := groupSchemeActionProjectionPseudofunctor T.X Y'
  exact desc.descentIso ≪≫
    dmStackDerivedPullbackEqualityAppIso (trivialDmStackGroupAction T Y).smul p
      (private_decl% (trivialDmStackGroupAction_smul_eq_proj T Y)) hY hTY K

/-- The derived coaction `K ⟶ Rp_* Lp^* K`, adjoint to the descent automorphism of `Lp^* K`. -/
def derivedWeightCoaction {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (K : DerivedCategory.{u + 1}
      (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X))
    (desc : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y) K
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (groupSchemeActionProduct
        (splitTorusOver S (ULift.{u} (Fin r))).X
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩).X)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (tripDom (S := S) (G := (splitTorusOver S (ULift.{u} (Fin r))).X)
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase))) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let Y' : StackOver S := ⟨YOver.X, YOver.toBase⟩
    let hTY := groupSchemeActionProduct_isDeligneMumford T Y' hY
    let p := groupSchemeActionProjectionPseudofunctor T.X Y'
    let φp := inducedEtaleRingedToposMorphism p hY hTY
    K ⟶ (unboundedTotalDirectImage φp).obj ((dmStackDerivedPullback p hY hTY).obj K) := by
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
  let Y' : StackOver S := ⟨YOver.X, YOver.toBase⟩
  let hTY := private_decl% (groupSchemeActionProduct_isDeligneMumford T Y' hY)
  let p := groupSchemeActionProjectionPseudofunctor T.X Y'
  let φp := inducedEtaleRingedToposMorphism p hY hTY
  let RY := structureSheafCommRing YOver.X.toSchPseudofunctor
  let RTY := structureSheafCommRing (groupSchemeActionProduct T.X Y').X.toSchPseudofunctor
  let adj := (Sheaf.derivedPullbackDirectImageAdjunction RY RTY φp).derivedAdj
  exact adj.homEquiv K ((dmStackDerivedPullback p hY hTY).obj K)
    (trivialActionDescentAut r Y hY K desc).hom

/-- The global derived weight-`χ` projector `e_χ : K ⟶ K`, defined by composing the derived
coaction `K ⟶ Rp_* Lp^* K` with the projection-formula identification
`Rp_* Lp^* K ≅ K ⊗^L 𝒪_Y[Λ]` and projecting to the `e^χ`-coefficient. -/
def derivedWeightProjector {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (K : DerivedCategory.{u + 1}
      (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X))
    (desc : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y) K
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (groupSchemeActionProduct
        (splitTorusOver S (ULift.{u} (Fin r))).X
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩).X)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (tripDom (S := S) (G := (splitTorusOver S (ULift.{u} (Fin r))).X)
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase)))
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) : K ⟶ K := by
  let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
  let Y' : StackOver S := ⟨YOver.X, YOver.toBase⟩
  exact
    derivedWeightCoaction r Y hY K desc ≫
    (splitTorusDerivedProjectionIso r Y' hY K desc.quasicoherent).hom ≫
    (𝟙 K ⊗ₘ ((DerivedCategory.singleFunctor (DifferentialStackModules YOver.X) 0).map
      (groupAlgebraCoordProj YOver.X r χ) ≫
      (HodgeAtoms.Stack.etaleDerivedTensorUnitIso YOver.X).inv)) ≫
    (ρ_ K).hom







/-- Let `S` be a scheme, `Y` a Deligne–Mumford stack over `S`, and `T` the rank-`r` split
torus over `S` acting trivially on `Y`. This predicate holds when, for every integer `n`,
`H^n(K)` is quasi-coherent and has a `T`-linearization induced by the descent data: the
ordinary linearization map is induced by the derived descent map through pullback comparison
isomorphisms for both pullbacks, each satisfying the derived pullback homology comparison
condition, with the resulting square commuting at `K`. It further requires that for every
integer `n` and character `χ`, the map on `H^n(K)` induced by the derived `χ`-projector is
the module `χ`-projector for this linearization. -/
def DerivedWeightCohomologyCompat {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (K : DerivedCategory.{u + 1}
      (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X))
    (desc : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y) K
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (groupSchemeActionProduct
        (splitTorusOver S (ULift.{u} (Fin r))).X
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩).X)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (tripDom (S := S) (G := (splitTorusOver S (ULift.{u} (Fin r))).X)
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase))) : Prop :=
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let Y' : StackOver S := ⟨YOver.X, YOver.toBase⟩
    let hTY := private_decl% (groupSchemeActionProduct_isDeligneMumford T Y' hY)
    let hTTY := private_decl% (groupSchemeActionTriple_isDeligneMumford T Y' hY)
    let RY := structureSheafCommRing YOver.X.toSchPseudofunctor
    let act := trivialDmStackGroupAction T Y
    let P := (groupSchemeActionProduct T.X Y').X
    let hDerivedProd := HodgeAtoms.Stack.smallEtaleHasDerivedCategory P
    let p : StackInGroupoids.Hom P YOver.X := groupSchemeActionProjectionPseudofunctor T.X Y'
  ∃ (hH : ∀ n : ℤ, (SheafOfModules.isQuasicoherent (ringCatSheaf RY))
            ((DerivedCategory.homologyFunctor (DifferentialStackModules YOver.X) n).obj K))
          (linH : ∀ n : ℤ, DmStackModuleLinearization S T.X hY act hTY hTTY
            ((DerivedCategory.homologyFunctor (DifferentialStackModules YOver.X) n).obj K)),
          (∀ n : ℤ, @IsInducedCohomologyLinearization P YOver.X p act.smul hY hTY
            (HodgeAtoms.Stack.smallEtaleHasDerivedCategory YOver.X) hDerivedProd K desc.descentIso.hom n
            (linH n).lin.hom) ∧
          ∀ (n : ℤ) (χ : TauCeti.SplitTorus.characterGroup (Fin r)),
            (DerivedCategory.homologyFunctor (DifferentialStackModules YOver.X) n).map
                (derivedWeightProjector r Y hY K desc χ) =
              moduleWeightProjector r Y hY _ (hH n) (linH n) χ


end HodgeAtoms
