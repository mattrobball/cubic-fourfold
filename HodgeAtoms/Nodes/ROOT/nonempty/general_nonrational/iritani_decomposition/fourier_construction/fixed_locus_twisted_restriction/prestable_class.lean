module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
public import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_prestable_triangles
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.smooth_base_transport
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.smooth_artin_chart
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.smooth_tensor_ge
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.marked_slice_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory_assembly
import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso_self
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Pretriangulated

/-- A fixed absolute theory computes the relative class over the smooth
stack of source curves once its complex fits the source deformation triangle.
No choice of the absolute arrow enters the comparison. -/
theorem bigJFixed_prestable_class
    {K : Type} [Field K] {S : Scheme.{0}}
    (u : StackInGroupoids.Hom (schemeStack S) (schemeStack (Spec (CommRingCat.of K))))
    {X C : StackOver (Spec (CommRingCat.of K))} {b c : ℤ} {r₁ r₀ s₁ s₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X)
    (hB : SmoothAlgebraicStackOfDimension ⟨schemeStack S, u⟩ b)
    (hC : SmoothAlgebraicStackOfDimension C c)
    (p : StackOver.Hom X ⟨schemeStack S, u⟩)
    (g : StackOver.Hom X C) (h : StackOver.Hom C ⟨schemeStack S, u⟩)
    (hSm : IsSmoothOver ⟨C.X, h.left⟩)
    (hf : p.left = g.left.vcomp h.left)
    (E : RelativePerfectObstructionTheory (X := X.X) (Y := schemeStack S) p.left hX.1 hB.1)
    (HE : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    (R : RelativePerfectObstructionTheory (X := X.X) (Y := C.X) g.left hX.1 hC.1)
    (H : BehrendFantechiConeWitness hX hC g R s₁ s₀)
    (T : StackCotangentTransitivityForComposite (X := X.X) (B := C.X) (S := schemeStack S)
      g.left h.left hX.1 hC.1 hB.1 R.presentation (hf ▸ E.presentation))
    (i : DerivedCategory.Q.obj E.resolution ⟶ DerivedCategory.Q.obj R.resolution)
    (δ : T.pullback⟦(1 : ℤ)⟧ ⟶ (DerivedCategory.Q.obj E.resolution)⟦(1 : ℤ)⟧)
    (tri : Triangle.mk i (R.morphism ≫ T.transitivity) δ ∈ distTriang _)
    (hd : c + (s₀ : ℤ) - s₁ = b + (r₀ : ℤ) - r₁) :
    rationalChowReindex (X := X.X) hd (behrendFantechiVirtualClass hX hC g R H) =
      behrendFantechiVirtualClass hX hB p E HE := by
  obtain ⟨A⟩ := nonempty_stableMapAbsoluteObstructionTheory g.left h.left p.left hf
    hX.1 hC.1 hB.1 R E.presentation T
  let z := isoTriangleOfIso₁₂ _ _ (rot_of_distTriang _ tri)
    (rot_of_distTriang _ A.homotopyFiber.distinguished) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  let := smallEtaleHasDerivedCategory X.X
  let j : @Iso _ (@instCategoryDerivedCategory _ _ _ (smallEtaleHasDerivedCategory X.X))
      (DerivedCategory.Q.obj E.resolution) A.homotopyFiber.fiber :=
    (shiftFunctor _ (1 : ℤ)).preimageIso (Triangle.π₃.mapIso z)
  have transport : ∀ {f f' : StackInGroupoids.Hom X.X (schemeStack S)} (e : f = f')
      (P : RelativeDmCotangentPresentation f),
      (e ▸ P : RelativeDmCotangentPresentation f').cotangentObject hX.1 hB.1 =
        P.cotangentObject hX.1 hB.1 := by
    intro f f' e P
    cases e
    rfl
  let a := j.hom ≫ A.morphism ≫ eqToHom (transport hf E.presentation)
  have aux {C : Type 2} [Category.{1} C] [Abelian C] [HasDerivedCategory.{1} C]
      {B D E F : DerivedCategory C} (i : B ≅ D) (f : D ⟶ E) (e : E = F)
      (h : IsIso ((DerivedCategory.homologyFunctor C 0).map f))
      (l : Epi ((DerivedCategory.homologyFunctor C (-1)).map f)) :
      IsIso ((DerivedCategory.homologyFunctor C 0).map (i.hom ≫ f ≫ eqToHom e)) ∧
      Epi ((DerivedCategory.homologyFunctor C (-1)).map (i.hom ≫ f ≫ eqToHom e)) := by
    subst F
    simp only [eqToHom_refl, Category.comp_id, CategoryTheory.Functor.map_comp]
    constructor <;> infer_instance
  obtain ⟨ha,hb⟩ := aux j A.morphism (transport hf E.presentation) A.isoH0 A.epiHMinus1
  let F : RelativePerfectObstructionTheory p.left hX.1 hB.1 :=
    { E with morphism := a, isoH0 := ha, epiHMinus1 := hb }
  have ranks : F.HasRanks r₁ r₀ := HE.geometry.ranks
  obtain ⟨HF⟩ := relativeBehrendFantechiConePresentation hX hB p F
    (RelativePerfectObstructionTheory.coneHypotheses_of_hasRanks hX hB p F ranks)
  have eq := behrendFantechiVirtualClass_eq_of_arrows hX hB p E F HE HF (Iso.refl _) rfl
  rw [rationalChowReindex_rfl] at eq
  refine Eq.trans ?_ eq
  obtain ⟨e,v,x,d,ht,hl,sq⟩ := verticalPrestableTriangles g.left h.left p.left hf hX.1 hC.1 hB.1
    R E.presentation T A F j (by
      change a = a ≫ (dmCotangentIdentitySquareIso hX.1 hB.1 p.left E.presentation E.presentation).hom
      rw [dmCotangentIdentitySquareIso_self, Category.comp_id])
  refine behrendFantechiVirtualClass_smoothBase_of_isZero hX hC hB g p h
    (fun _ t ht => smoothAtlasComposite hC.1 h.left hSm t ht) e F HF R H T.pullback
    (markedSliceDualVanishing hX F R T.pullback v x _ ht ?_) v x _ _ rfl d ht hl sq rfl hd
  intro N hn
  rw [T.pullback_eq]
  exact smoothCotangentTensorGE g.left h.left hX.1 hC.1 hB.1 hSm R.presentation _ _ _ T.atlasLift N hn

end HodgeAtoms.Stack
