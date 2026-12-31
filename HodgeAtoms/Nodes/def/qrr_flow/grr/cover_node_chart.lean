module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.actual_chart.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_ambient_pullback_ker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.node_split
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.cartesian_helpers
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.cells
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_reduction.component_pullback.identity_square
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import StacksFrontier.AlgebraicGeometry.Duality.ExtensionZeroCoherent.DeligneSystemCovering
import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Smooth
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack QRR
open scoped Classical
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" A "," B ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
  Pseudofunctor.StrongTrans.homCategory f g)
local notation "U(" V "," X ")" => (⟨StableMapMarkedCotangentPresentation.U V,
  (StableMapMarkedCotangentPresentation.π V).vcomp (StackOver.toBase X)⟩ : StackOver S₀)

/-- The actual nodal centre is the nonsmooth locus on a chart of the marked presentation. -/
theorem qrrCoverNodeChart (A : SmoothProjectiveComplexVariety) (n : ℕ) (δ : H₂(A))
    (s : δ ≠ 0 ∨ 3 ≤ n+1)
    (B : GWSmoothingAmbient (actualStabilizationStableRange A (n+1) δ s).2.val.2.1)
    {hM : IsDeligneMumford M(A,n+1,δ).X}
    (W : StableMapMarkedCotangentPresentation A (n+1) δ hM)
    (f : StackOver.Hom M(A,n+2,δ) U(W,M(A,n+1,δ))) (hf : f.left.IsFiberwiseEquiv)
    (c : Cell(M(A,n+2,δ).X,M(A,n+1,δ).X;f.left.vcomp W.π,
      (actualStabilizationStableRange A (n+1) δ s).2.val.2.1.left)) :
    let i := (StackOver.twoFibreProductFst B.toTotal B.inc).left.vcomp f.left
    ∃ (chart : NodalSchemeChart W.π) (_ : IsRepresentableWith (HoldsViaSome @Etale) chart.toBase)
      (_ : IsRepresentableWith (HoldsViaSome @Surjective) chart.toBase)
      (L : Scheme.{0}) (l : L ⟶ chart.curve) (_ : AlgebraicGeometry.IsClosedImmersion l)
      (u : StackInGroupoids.Hom (schemeStack L) (StackOver.twoFibreProduct B.toTotal B.inc).X)
      (_ : IsTwoCartesian u (schemeStackMap l) i chart.toCurve)
      (fp : LocallyOfFinitePresentation chart.family),
      Set.range l = (show Set chart.curve from @Scheme.Hom.smoothLocus _ _ chart.family fp)ᶜ := by
  intro i
  obtain ⟨_, _, a, et, sur⟩ := qrrActualChart A (n+1) δ s
  have he : ∀ V, (f.left.app V).toFunctor.IsEquivalence :=
    fun V => (StackInGroupoids.Hom.isFiberwiseEquiv_iff f.left).mp hf V.as.unop
  have ct := isTwoCartesian_swap (show IsTwoCartesian a.toCurve (schemeStackMap a.family)
      (actualStabilizationStableRange A (n+1) δ s).2.val.2.1.left a.toBase from
    ⟨a.cartesian.square, a.cartesian.apex_eq, a.cartesian.fst_heq, a.cartesian.snd_heq⟩)
  have tr := isTwoCartesian_postcomp_left_of_equiv
    (isTwoCartesian_of_iso_bottom c.some.symm ct) he (e := f.left) (bot' := W.π) rfl
  obtain ⟨Q, ha, hb, hc⟩ := isTwoCartesian_swap tr
  let chart : NodalSchemeChart W.π :=
    ⟨a.base, a.baseCompact, a.baseQuasiSeparated, a.curve, a.toBase,
      a.toCurve.vcomp f.left, a.family, a.prestable, TwoCartesianSquareAt.mk Q ha hb hc⟩
  let d := (StackOver.twoFibreProductFst B.toTotal B.inc).left
  have hd := isClosedImmersion_twoFibreProductFst B.inc B.toTotal
    (((isStackRegularClosedImmersionOfCodimension_iff 2 _).1 B.regular).1)
  obtain ⟨L,l,hl,u,sq⟩ := qrrClosedSchemeChart d hd a.toCurve
  have t := isTwoCartesian_id_of_fullyFaithful a.toCurve f.left
    (fun b => ⟨(he b).full, (he b).faithful⟩) (Iso.refl _)
  have sq' : IsTwoCartesian u (schemeStackMap l) i chart.toCurve :=
    isTwoCartesian_swap (isTwoCartesian_of_iso_top_bot
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (schemeStackMap l)) (Iso.refl _)
      (isTwoCartesian_swap (isTwoCartesian_paste_top sq (isTwoCartesian_swap t))))
  have := a.prestable
  refine ⟨chart, et, sur, L, l, hl, u, sq', inferInstanceAs (LocallyOfFinitePresentation a.family), ?_⟩
  change Set.range l = (a.family.smoothLocus : Set a.curve)ᶜ
  ext x
  obtain ⟨V', hv, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (show a.family x ∈ (⊤ : a.base.Opens) from trivial)
  let V : a.base.affineOpens := ⟨V', hv⟩
  let U := a.family ⁻¹ᵁ V.val
  let T : Scheme.{0} := U.toScheme
  let y : T := ⟨x, hx⟩
  let g : T ⟶ Spec (.of Γ(a.base, V)) := (a.family ∣_ V.val) ≫ V.property.isoSpec.hom
  let : T.Over (Spec (.of Γ(a.base, V))) := OverClass.ofHom g
  have : AtWorstNodalOfRelativeDimensionOne (T ↘ Spec (.of Γ(a.base, V))) :=
    (MorphismProperty.cancel_right_of_respectsIso @AtWorstNodalOfRelativeDimensionOne _
      V.property.isoSpec.hom).mpr
        (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := a.family ∣_ V.val))
  have : SyntomicOfRelativeDimension 1 (T ↘ Spec (.of Γ(a.base, V))) :=
    (‹AtWorstNodalOfRelativeDimensionOne (T ↘ Spec (.of Γ(a.base, V)))›).syntomic
  have hker := gwSmoothingAmbient_nodalChart_pullback_ker_eq_singularLocus B a l u sq V
  have hsupp : (T.singularLocus Γ(a.base, V)).support = Set.range (l ∣_ U) := by
    rw [← hker, Scheme.Hom.support_ker, (l ∣_ U).isClosedEmbedding.isClosed_range.closure_eq]
  change U.ι.base y ∈ Set.range l.base ↔ U.ι y ∉ a.family.smoothLocus
  rw [← Set.mem_preimage, ← Stacks.AlgebraicGeometry.range_morphismRestrict]
  change y ∈ Set.range (l ∣_ U) ↔ _
  rw [← hsupp]
  refine (Scheme.mem_support_singularLocus_iff_notMem_smoothLocus (R := Γ(a.base, V)) T y).trans ?_
  change y ∉ ((a.family ∣_ V.val) ≫ V.property.isoSpec.hom).smoothLocus ↔ _
  rw [mem_smoothLocus_comp_iso, Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
    (isPullback_morphismRestrict a.family V.val).flip (.inr inferInstance)]
  rfl

end HodgeAtoms
