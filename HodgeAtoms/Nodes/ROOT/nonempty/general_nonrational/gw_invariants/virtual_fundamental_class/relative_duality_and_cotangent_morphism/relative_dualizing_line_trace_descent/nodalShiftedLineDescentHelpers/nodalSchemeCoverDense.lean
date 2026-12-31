module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalSchemeSliceData
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_local_cover_lifting.points_surjective_comp_atlas
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v u₁ v₁
local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => Sheaf.modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


local notation "Site(" X ")" => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X)
attribute [local instance] CategoryTheory.uliftCategory

/-- The full family of representable étale maps from schemes to a stack is cover dense on its algebraic-space étale site. -/
theorem nodalSchemeCoverDense (X : StackInGroupoids.{u}) :
    (inducedFunctor (fun b : (Σ T : Scheme.{u}, {g : StackInGroupoids.Hom (schemeStack T) X // IsRepresentableWith (HoldsViaSome @Etale) g}) => (⟨AlgSpace.ofScheme.obj b.1, b.2.val, b.2.property⟩ : Site(X)))).IsCoverDense
      (etaleTopology X.toSchPseudofunctor) := by
  refine Functor.isCoverDense_of_generate_singleton_functor_π_mem

    (G := (inducedFunctor (fun b : (Σ T : Scheme.{u}, {g : StackInGroupoids.Hom (schemeStack T) X // IsRepresentableWith (HoldsViaSome @Etale) g}) => (⟨AlgSpace.ofScheme.obj b.1, b.2.val, b.2.property⟩ : Site(X)))))
    (K := etaleTopology X.toSchPseudofunctor) ?_
  intro W
  obtain ⟨U, a, ha⟩ := W.V.property.exists_etaleAtlas
  let p : StackInGroupoids.Hom (schemeStack U) (ofAlgSpace W.V) :=
    HodgeAtoms.Stack.ofPresheafHom a
  have hp_hom : homOfStrongTrans p = a := by
    ext b x
    rfl
  have hrep : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans (ofAlgSpace W.V).toSchPseudofunctor),
      ∃ R : SpaceRep p t, HoldsViaSome @Etale R.toBase ∧ HoldsViaSome @Surjective R.toBase := by
    intro T t
    let g : yoneda.obj T ⟶ W.V.obj := homOfStrongTrans t
    obtain ⟨Z, z, fst, hpb⟩ := ha.etale.1 g
    have hpb' : IsPullback fst (yoneda.map z) (homOfStrongTrans p) g := by
      simpa [hp_hom] using hpb
    obtain ⟨R, e, hR⟩ := exists_spaceRep_toBase_eq
      (X := AlgSpace.ofScheme.obj U) (Y := W.V) (m := p) (t := t)
      (IsAlgebraicSpace.yoneda_obj Z) hpb'
    let R' : SpaceRep p t := R
    have e' : R'.space = yoneda.obj Z := e
    have hR' : R'.toBase = eqToHom e' ≫ yoneda.map z := hR
    let π : EtalePresentation R'.space :=
      { U := Z
        a := eqToHom e'.symm
        isEtaleAtlas := EtaleAtlas.of_isIso (eqToHom e'.symm) }
    have hcomp : yoneda.preimage (π.a ≫ R'.toBase) = z := by
      simp [π, hR']
    refine ⟨R', ⟨π, ?_⟩, ⟨π, ?_⟩⟩
    · rw [hcomp]
      exact ha.etale.2 g fst z hpb
    · rw [hcomp]
      exact ha.surjective.2 g fst z hpb
  have hpE : IsRepresentableWith (HoldsViaSome @Etale) p := by
    refine ⟨fun T => isGroupoid (yoneda.obj U) T, fun T => isGroupoid W.V.obj T,
      fun T t => ?_⟩
    obtain ⟨R, hE, -⟩ := hrep T t
    exact ⟨R, hE⟩
  have hpS : IsRepresentableWith (HoldsViaSome @Surjective) p := by
    refine ⟨fun T => isGroupoid (yoneda.obj U) T, fun T => isGroupoid W.V.obj T,
      fun T t => ?_⟩
    obtain ⟨R, -, hS⟩ := hrep T t
    exact ⟨R, hS⟩
  let Q : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    { V := AlgSpace.ofScheme.obj U
      v := p.vcomp W.v
      isEtale := compositionRepresentableEtale p W.v hpE W.isEtale }
  let φ : AlgSpace.ofScheme.obj U ⟶ W.V := ObjectProperty.homMk a
  let f : EtaleSiteHom Q W := ⟨φ,
    by open scoped Pseudofunctor.StrongTrans in exact Iso.refl _⟩
  let g : Q ⟶ W := f
  refine ⟨⟨U, p.vcomp W.v, Q.isEtale⟩, g, ?_⟩
  have hcover : Presieve.singleton g ∈ etalePrecoverage X.toSchPseudofunctor W := by
    constructor
    · intro Z h hmem
      cases hmem
      change IsEtaleSpaceHom φ
      exact isEtaleSpaceHom_of_etaleAtlas φ ha
    · intro x
      obtain ⟨y, hy⟩ := points_map_comp_etaleAtlas_surjective
        (𝟙 (yoneda.obj U)) (by
          refine ⟨⟨U, 𝟙 _, EtaleAtlas.of_isIso (𝟙 _)⟩, ?_⟩
          simpa using (inferInstance : Surjective (𝟙 U))) a ha x
      exact ⟨Q, g, by simp, y, by
        change Points.map a y = x
        exact hy⟩
  exact CategoryTheory.Precoverage.generate_mem_toGrothendieck hcover



end HodgeAtoms
