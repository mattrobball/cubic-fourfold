module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_cotangent
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import Mathlib.Algebra.Category.Grp.Zero
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.marked_virtual
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.marked_image_sections
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_cotangent.api
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.local_sieve
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.marked_change_base
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.marked_image_exists
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.obstruction_dual_injective
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.marked_image_transport
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dual_bundle_vanishing
import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso_self
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.globalTwoTermPresentation.with_dual.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dm_stack_derived_pullback_degree

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Pretriangulated
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory CategoryTheory.uliftCategory
  MarkedConeSlice.hFl MarkedConeSlice.hAb

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

set_option quotPrecheck false
local notation "sl(" Z ")" => StackOver.ofSlice (MarkedConeSlice.F Z) (MarkedConeSlice.hF Z)
  (MarkedConeSlice.hStk Z)
local notation "ringF(" Z ")" => @StackBigFlatSite.structureSheafAsSmall.{0,1,1} _ (MarkedConeSlice.F Z) (fun T => (MarkedConeSlice.hF Z) (op T)) (MarkedConeSlice.site Z)
local notation "mods(" Z ")" => SheafOfModules.{1} (ringCatSheaf ringF(Z))
local notation "pt(" Z ")" => Pseudofunctor.CoGrothendieck.map (MarkedConeSlice.e Z).inv ⋙
  sliceExtensionTotalComparison (MarkedConeSlice.F Z) ⋙
  (AsSmall.up : _ ⥤ AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck)
local notation "topos(" Z ")" => bigFlatToSmallEtaleRingedTopos (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
local notation "ob(" Z "," h "," E ")" => (dmStackDerivedPullback (MarkedConeSlice.e Z).hom
  (h).1 (MarkedConeSlice.hM Z).1).obj
  (DerivedCategory.Q.obj (RelativePerfectObstructionTheory.resolution E))
local notation "du(" Z ")" => (DmStackDualComplex (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
  topos(Z) (HodgeAtoms.derivedSheafMonoidalClosedData ringF(Z)))
local notation "dualF(" Z "," h "," E ")" => (DmStackDualComplex (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
  topos(Z) (HodgeAtoms.derivedSheafMonoidalClosedData ringF(Z))).obj (op ob(Z,h,E))
local notation "dx(" Z "," h ")" => ((dmStackDerivedPullback (MarkedConeSlice.e Z).hom
  (h).1 (MarkedConeSlice.hM Z).1).op ⋙ du(Z))
local notation "cot(" A "," h "," g ")" => (RelativeDmCotangentPresentation.cotangentObject (h).1 (g).1 A)
local notation "hOne(" Z ")" => DerivedCategory.homologyFunctor (mods(Z)) 1
local notation "Jf(" Z ")" => (AsSmall.down : AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck ⥤ _).inducedTopology
  (@StackBigFlatSite.siteTopology _ _ (fun T => (MarkedConeSlice.hF Z) (op T)) (MarkedConeSlice.site Z))
local notation "ab(" Z ")" => (SheafOfModules.toSheaf (ringCatSheaf ringF(Z)) : (mods(Z)) ⥤ Sheaf Jf(Z) AddCommGrpCat.{1})

set_option backward.isDefEq.respectTransparency false in
/-- On a slice of `X`, the image of the intrinsic normal cone in the obstruction dual of a perfect obstruction theory is
the image of a cone in the dual of the cotangent complex under the dual of the obstruction arrow. -/
theorem exists_markedCotangentFactor {k : Type} [Field k] {X B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b) (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) (Z : MarkedConeSlice X) (P) (hP : IsMarkedImage hX hB p E Z P) :
    ∃ R, IsMarkedCotangentImage hX hB p E.presentation Z R ∧
      P = fun y n => ∃ l, R y l ∧ ((hOne(Z)).map ((dx(Z,hX)).map E.morphism.op)).val.app (op ((pt(Z)).obj y)) l = n := by
  obtain ⟨R, hR, h⟩ := markedConeFactor hX hB p E E.presentation Z P hP
  have he : E.morphism ≫ (dmCotangentIdentitySquareIso hX.1 hB.1 p.left E.presentation E.presentation).hom = E.morphism := by
    rw [dmCotangentIdentitySquareIso_self]
    exact Category.comp_id _
  rw [he] at h
  exact ⟨R, hR, funext fun y => funext fun n => propext (h y n)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Let `X → B' → B` have smooth bases, let the map `B' → B` keep smooth charts smooth, and let the obstruction theories `E` over
`B` and `F` over `B'` differ by a complex `A` on `X`, compatibly with the cotangent complexes. If the dual of `A` has no first
cohomology on the slices of `X`, then the two virtual classes agree. -/
theorem behrendFantechiVirtualClass_smoothBase_of_isZero {K : Type} [Field K]
    {X B' B : StackOver (Spec (CommRingCat.of K))} {b b' : ℤ} {r₁ r₀ s₁ s₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hB' : SmoothAlgebraicStackOfDimension B' b')
    (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B') (q : StackOver.Hom X B) (π : StackOver.Hom B' B)
    (hπ : ∀ (P : Scheme.{0}) (t : (schemeStack P).toSchPseudofunctor ⟶ B'.X.toSchPseudofunctor),
      IsRepresentableWith (HoldsViaSome @Smooth) t → IsRepresentableWith (HoldsViaSome @Smooth) (t ≫ π.left))
    (e : ((𝟙 _ : X.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≫ q.left :
      X.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ p.left ≫ π.left)
    (E : RelativePerfectObstructionTheory (X := X.X) (Y := B.X) q.left hX.1 hB.1)
    (hE : BehrendFantechiConeWitness (E := E) hX hB q r₁ r₀)
    (F : RelativePerfectObstructionTheory (X := X.X) (Y := B'.X) p.left hX.1 hB'.1)
    (hF : BehrendFantechiConeWitness (E := F) hX hB' p s₁ s₀)
    (A : DerivedCategory (DifferentialStackModules X.X)) (hz : ∀ Z : MarkedConeSlice X, IsZero ((hOne(Z)).obj ((dx(Z,hX)).obj (op A))))
    (u : A ⟶ DerivedCategory.Q.obj E.resolution)
    (x : DerivedCategory.Q.obj E.resolution ⟶ DerivedCategory.Q.obj F.resolution)
    (w : DerivedCategory.Q.obj F.resolution ⟶ A⟦(1 : ℤ)⟧)
    (m : E.presentation.cotangentObject hX.1 hB.1 ⟶ F.presentation.cotangentObject hX.1 hB'.1)
    (hm : m = (dmDerivedPullbackIdentityIso X.X hX.1).inv.app _ ≫
      (RelativeDmCotangentDescent hX.1 hX.1 hB.1 hB'.1 q.left p.left (𝟙 _) π.left e
        E.presentation F.presentation).val)
    (δ : F.presentation.cotangentObject hX.1 hB'.1 ⟶ A⟦(1 : ℤ)⟧)
    (h₁ : Triangle.mk u x w ∈ distTriang _) (h₂ : Triangle.mk (u ≫ E.morphism) m δ ∈ distTriang _)
    (sq : x ≫ F.morphism = E.morphism ≫ m) (hw : F.morphism ≫ δ = w)
    (hd : b' + (s₀ : ℤ) - s₁ = b + (r₀ : ℤ) - r₁) :
    rationalChowReindex (X := X.X) hd (behrendFantechiVirtualClass hX hB' p F hF) =
      behrendFantechiVirtualClass hX hB q E hE := by
  subst hm
  have main := behrendFantechiVirtualClass_of_markedTransport hX hB' p F hB q E hF hE (b + (r₀ : ℤ) - r₁) hd rfl ?_
  · rwa [rationalChowReindex_rfl] at main
  intro Z W P Q hP hQ
  obtain ⟨R', hR', hPR⟩ := exists_markedCotangentFactor hX hB' p F Z P hP
  obtain ⟨Qz, hQz⟩ := exists_isMarkedImage hX hB q E hE.presentation.obstructionRanks Z
  obtain ⟨Rz, hRz, hQzR⟩ := exists_markedCotangentFactor hX hB q E Z Qz hQz
  obtain ⟨Rw, hRw, hQR⟩ := exists_markedCotangentFactor hX hB q E W Q hQ
  subst hPR hQR
  obtain ⟨L, hL, hLa, t, nat, lin, i, loc⟩ := markedLocalTransport hX hB q E.presentation Z W Rz Rw hRz hRw
  obtain ⟨Pr, b₀, b₁, hb⟩ := exists_presentation_withDual hX hB q E hE.M₁ hE.M₀ hE.δ hE.dualIso₀ hE.dualIso₁ hE.dualIsoEq
  have epi : Epi ((hOne(W)).map ((dx(W,hX)).map x.op)) := by
    obtain ⟨⟨_, _⟩, -⟩ := dmStackDerivedPullback_isTriangulated_isLE W.e.hom hX.1 W.hM.1
    obtain ⟨w₀, ex⟩ := HodgeAtoms.dmStackDual_triangle_exact W.F W.hF W.hStk W.site W.hM.1 topos(W) _
      ((dmStackDerivedPullback W.e.hom hX.1 W.hM.1).map_distinguished _ h₁) 1
    exact ex.epi_f ((hz W).eq_of_tgt _ _)
  refine ⟨L, hL, hLa, t, nat, lin, i.app (op (DerivedCategory.Q.obj F.resolution)), (dx(W,hX)).map x.op, epi,
    fun y n => markedLocally W dualF(W,hX,E) (fun y n => ∃ l, Rw y l ∧
      ((hOne(W)).map ((dx(W,hX)).map E.morphism.op)).val.app (op ((pt(W)).obj y)) l = n) y n, fun d y s => ?_,
    fun d y s => markedImageLocalOnSections hX hB q E W _ hQ d y s⟩
  intro n
  have s₁ := markedImageLocalOnSections hX hB' p F Z _ hP d y s
  have s₂ := markedLocally_changeBase hX hB' hB p q π hπ e E.presentation F.presentation Z Rz R' hRz hR' (hz Z)
    E.morphism F.morphism δ h₁ h₂ sq hw Pr hE.δ b₀ b₁ hb
    (fun T V => obstructionDual_injective hX hB q E hE.presentation.obstructionRanks Z T V) y n
  have s₃ := markedLocally_image_transport hX Z W L t nat i E.morphism Rz Rw loc y
    (((hOne(Z)).map ((dx(Z,hX)).map x.op)).val.app (op ((pt(Z)).obj y)) n)
  have s₄ := markedSection_transport_naturality hX Z W L t nat i x y n
  refine s₁.trans (s₂.trans (s₃.trans ?_))
  rw [s₄]

end HodgeAtoms.Stack
