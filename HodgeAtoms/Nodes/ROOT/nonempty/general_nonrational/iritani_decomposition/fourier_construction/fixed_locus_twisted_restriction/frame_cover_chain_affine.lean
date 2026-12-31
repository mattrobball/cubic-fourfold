module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_two_term_presentation

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame


public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.etale_frame_splitting
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.site_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.api
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.free_refinement
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.slice_over_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_cover_square_affine
public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}


open DerivedCategory (Q)

theorem chartSlice_overMap_scheme_affine (hX : IsDeligneMumford X)
    {c b : RelativeConeEmbeddingChart p}
    (f : (normalSheafChartEtaleObject b).object ⟶ (normalSheafChartEtaleObject c).object)
    (a : b.U ⟶ c.U) (hf : EtaleSiteHom.φ f = AlgSpace.ofScheme.map a) :
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)
    let hV := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj b.U)
    let R := structureSheafCommRing X.toSchPseudofunctor
    let RU := structureSheafCommRing (schemeStack c.U).toSchPseudofunctor
    let RV := structureSheafCommRing (schemeStack b.U).toSchPseudofunctor
    Nonempty (normalChartSliceModules hX (normalSheafChartEtaleObject c).object ⋙
        Sheaf.modulePullback RU RV (inducedEtaleRingedToposMorphism (schemeStackMap a) hU hV) ≅
      SheafOfModules.overMap (ringCatSheaf R) f ⋙
        normalChartSliceModules hX (normalSheafChartEtaleObject b).object) := by
  intro hU hV R RU RV
  have he : schemeStackMap a = algebraicSpaceStackMap (EtaleSiteHom.φ f) := by
    rw [hf]
    exact schemeStackMap_def a
  rw [he]
  exact chartSlice_overMap_iso hX f

/-- A covering sieve supporting local representatives gives a representative
on a refined embedding chart with affine ambient scheme through the specified point. -/
theorem exists_chartPointChainMap_affine (hX : IsDeligneMumford X)
    (c : RelativeConeEmbeddingChart p) (x : c.U)
    {P T : CochainComplex Mod((schemeStack c.U).toSchPseudofunctor) ℤ}
    (χ : Q.obj P ⟶ Q.obj T) :
    let Z := (normalSheafChartEtaleObject c).object
    let R := structureSheafCommRing X.toSchPseudofunctor
    let RU := structureSheafCommRing (schemeStack c.U).toSchPseudofunctor
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)
    ∀ (W : Sieve Z), W ∈ etaleTopology X.toSchPseudofunctor Z →
    (∀ {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (f : V ⟶ Z), W f →
      ∀ {D : Type 2} [Category.{1} D] [Abelian D] [HasDerivedCategory.{1} D]
        (G : Mod((schemeStack c.U).toSchPseudofunctor) ⥤ D) [G.Additive]
        {LG : DerivedCategory Mod((schemeStack c.U).toSchPseudofunctor) ⥤ DerivedCategory D}
        (b : Q ⋙ LG ⟶ G.mapHomologicalComplex (.up ℤ) ⋙ Q)
        (H : SheafOfModules.{1} ((ringCatSheaf R).over V) ⥤ D) [H.IsEquivalence],
        ((normalChartSliceModules hX Z ⋙ G) ≅ (SheafOfModules.overMap (ringCatSheaf R) f ⋙ H)) →
        ∃ v : (G.mapHomologicalComplex (.up ℤ)).obj P ⟶ (G.mapHomologicalComplex (.up ℤ)).obj T,
          LG.map χ ≫ b.app T = b.app P ≫ Q.map v) →
    ∃ (b : RelativeConeEmbeddingChart p) (θ : b.point ⟶ c.point)
      (sq : RelativeChartSquare (p := p) (p' := p) (g := 𝟙 X.toSchPseudofunctor)
        (i := 𝟙 S.toSchPseudofunctor) ((Bicategory.leftUnitor p) ≪≫ (Bicategory.rightUnitor p).symm) c b),
      Etale θ.base ∧ x ∈ Set.range θ.base ∧ θ.base = sq.h ∧ IsAffine b.P ∧
      Nonempty ((normalSheafChartEtaleObject b).object ⟶ Z) ∧
      let hV := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj b.U)
      let RV := structureSheafCommRing (schemeStack b.U).toSchPseudofunctor
      let g := schemeStackMap sq.h
      let ψ := inducedEtaleRingedToposMorphism g hU hV
      let G := Sheaf.modulePullback RU RV ψ
      letI : G.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RU RV ψ).choose
      let β := Sheaf.ringedToposPullbackCochainComparison RU RV ψ
      ∃ v : (G.mapHomologicalComplex (.up ℤ)).obj P ⟶ (G.mapHomologicalComplex (.up ℤ)).obj T,
        (Sheaf.ringedToposTotalLeftPullback RU RV ψ).map χ ≫ β.app T = β.app P ≫ Q.map v := by
  intro Z R RU hU W hw h
  obtain ⟨b, θ, sq, f, ht, hx, he, hf, haff, hwf⟩ := exists_chartSquare_in_sieve_affine hX c x hw
  refine ⟨b, θ, sq, ht, hx, he, haff, ⟨f⟩, ?_⟩
  intro hV RV g ψ G β
  let : G.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RU RV ψ).choose
  let V := (normalSheafChartEtaleObject b).object
  let H : SheafOfModules.{1} ((ringCatSheaf R).over V) ⥤ Mod((schemeStack b.U).toSchPseudofunctor) :=
    normalChartSliceModules hX V
  let : H.IsEquivalence := normalChartSliceModules_isEquivalence X hX V
  have e := chartSlice_overMap_scheme_affine hX (c := c) (b := b) f sq.h hf
  exact h (V := V) f hwf (D := Mod((schemeStack b.U).toSchPseudofunctor)) G
    (LG := Sheaf.ringedToposTotalLeftPullback RU RV ψ) β H e.some

end HodgeAtoms.Stack
