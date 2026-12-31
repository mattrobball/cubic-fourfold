module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_ambient
import HodgeAtoms.Nodes.«def».qrr_flow.grr.ambient_space
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.smoothing_ambient
import HodgeAtoms.Nodes.Concepts.stack_smooth_fundamental_rational_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_postcomp.exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_postcomp.iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_regular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.separating_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The universal curve, as a stack over the complex numbers. -/
local notation "U(" V "," X ")" => (⟨StableMapMarkedCotangentPresentation.U V,
  (StableMapMarkedCotangentPresentation.π V).vcomp (StackOver.toBase X)⟩ : StackOver S₀)
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)
/-- The point of the universal curve is a node that separates the first mark from the next two marks. -/
local notation "Sep(" Y "," s "," e "," β "," V "," k "," ν ")" =>
  ∃ (I : Finset (Fin s)) (δ₁ δ₂ : H₂(Y))
    (x : StackOver.Hom (schemeOverStack (Over.mk k)) M(Y,(I.card + 2),δ₁))
    (y : StackOver.Hom (schemeOverStack (Over.mk k)) M(Y,(Iᶜ.card + 3),δ₂))
    (g : StackOver.Hom (schemeOverStack (Over.mk k)) M(Y,(s + 3),β))
    (G : OneNodeCutGluing Y (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) (e I) x y g),
    G.IsNode V ν

/-- The stable maps to a smooth projective variety with at least three marks have a smoothing family
on whose base the cotangent line at the first mark is represented by the nodes that separate the
first mark from the next two. -/
theorem trrSeparatingAmbient_exists (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) (s : ℕ)
    (e : ∀ I : Finset (Fin s),
      OneNodeMarks (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) ≃ Fin (s + 3))
    (el : ∀ (I : Finset (Fin s)) (t : Fin (I.card + 1)),
      e I (.inl ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩) =
        (Fin.cons 0 (fun t => (I.orderEmbOfFin rfl t).succ.succ.succ) :
          Fin (I.card + 1) → Fin (s + 3)) t)
    (er : ∀ (I : Finset (Fin s)) (t : Fin (Iᶜ.card + 2)),
      e I (.inr ⟨t.succ, Fin.succ_ne_zero t⟩) =
        (Fin.cons 1 (Fin.cons 2 (fun t => (Iᶜ.orderEmbOfFin rfl t).succ.succ.succ)) :
          Fin (Iᶜ.card + 2) → Fin (s + 3)) t)
    (hM : IsSeparatedDMFiniteType (stableMapDMRealization Y (s + 3) β)) :
    Nonempty (TrrSeparatingAmbient Y β s e hM) := by
  obtain ⟨A, m, j, hP, hj⟩ := qrrFlowGRRAmbient_exists Y
  obtain ⟨d, _, g, hg⟩ : ∃ d, IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β = d ∧
      ∃ g : StackOver.Hom M(Y,(s + 3),β) M(A,(s + 3),d), QrrFlowGRRPostcomp j g :=
    ⟨_, rfl, qrrFlowGRRPostcomp_exists Y A j (s + 3) β⟩
  have hA := stableMapDMRealization_dm A (s + 3) d
  let V := chosenStableMapMarkedCotangentPresentation Y (s + 3) β hM.1
  let W := chosenStableMapMarkedCotangentPresentation A (s + 3) d hA.1
  let π : StackOver.Hom U(V,M(Y,(s + 3),β)) M(Y,(s + 3),β) := Over.homMk V.π rfl
  let ρ : StackOver.Hom U(W,M(A,(s + 3),d)) M(A,(s + 3),d) := Over.homMk W.π rfl
  obtain ⟨b, cart, law⟩ := exists_isCurvePostcomp j g hg V W π rfl ρ rfl
  have sB := qrrFlowGRRProjectiveAmbient_smooth A m hP (s + 3) d
  have dB : SmoothAlgebraicStackOfDimension M(A,(s + 3),d) (gwVirtualDimension A (s + 3) d) :=
    ⟨hA.1.isAlgebraicStack, sB, qrrExpectedDimension A m hP (s + 3) d sB⟩
  have sT : IsSmoothOver U(W,M(A,(s + 3),d)) := qrrMarkedSmooth A m hP (s + 3) d W
  obtain ⟨cY, etY, surY⟩ := qrrMarkedChart V
  have hC : IsSeparatedDMFiniteType U(V,M(Y,(s + 3),β)) := qrrMarkedDM V π rfl cY etY surY
  obtain ⟨c, et, sur⟩ := qrrMarkedChart W
  have hT : IsSeparatedDMFiniteType U(W,M(A,(s + 3),d)) := qrrMarkedDM W ρ rfl c et sur
  obtain ⟨N, hN, sN, i, reg, L, l, cl, u, sq, fp, sing⟩ := qrrNodalCenter hT hA ρ sB sT c et sur
  obtain ⟨S, hS, σ, closed, opn, sep⟩ := exists_separatingNodes e W hT ρ rfl hN i ((isStackRegularClosedImmersionOfCodimension_iff 2 _).mp reg).1 c et sur l cl u sq fp sing
  have regS := isStackRegularClosedImmersionOfCodimension_comp_open hS hN hT σ closed opn i reg
  have prop := isProper_closed_universalCurve hA W ρ rfl hS cmp(σ,i;S,U(W,M(A,(s + 3),d))) ((isStackRegularClosedImmersionOfCodimension_iff 2 _).mp regS).1
  have dS := smoothOfDimension_of_regular_in_curve hS hN hT hA dB sT sN ρ (qrrMarkedFlat W).1 (qrrMarkedFlat W).2
    σ opn i reg
  obtain ⟨zA, fA⟩ := exists_fundamentalRationalClass_of_smooth hA dB
  obtain ⟨zS, fS⟩ := exists_fundamentalRationalClass_of_smooth hS dS
  exact ⟨{
    pres := V
    π := π
    π_eq := rfl
    curveDM := hC
    flat := (qrrMarkedFlat V).1
    one := (qrrMarkedFlat V).2
    ambient := {
      total := U(W,M(A,(s + 3),d))
      base := M(A,(s + 3),d)
      nodes := N
      totalDM := hT
      baseDM := hA
      nodesDM := hN
      smoothTotal := sT
      smoothBase := sB
      smoothNodes := sN
      family := ρ
      toTotal := b
      toBase := g
      cartesian := cart
      inc := i
      regular := reg
      chart := c
      etale := et
      covers := sur
      locus := L
      inclusion := l
      closed := cl
      toNodes := u
      nodeSquare := sq
      fp := fp
      singular := sing }
    familyFlat := (qrrMarkedFlat W).1
    familyOne := (qrrMarkedFlat W).2
    dim := gwVirtualDimension A (s + 3) d
    smooth := dB
    approximations := hasSchemeApproximations_universalCurve hA dB W ρ rfl
    S := S
    sepDM := hS
    σ := σ
    closed := closed
    isOpen := opn
    regular := regS
    proper := prop
    separating := fun K _ _ k ν => (sep K k cmp(ν,b;(schemeOverStack (Over.mk k)),U(W,M(A,(s + 3),d)))).trans
      (separating_iff_of_isCurvePostcomp j e V W b.left law K k ν.left).symm
    line := stableMapPsiPowerCotangentModule A (s + 3) d hA.1 W 0
    invertible := inferInstance
    line_iso := psiCotangentModule_postcomp_iso j g hg hM.1 hA.1 0
    baseClass := zA
    base_fundamental := fA
    sepClass := zS
    sep_fundamental := fS
    divisor := firstCotangent_eq_push_separatingNodes A m hP d e el er hA W ρ rfl hS dB dS
      cmp(σ,i;S,U(W,M(A,(s + 3),d))) regS sep prop zA fA zS fS }⟩

end HodgeAtoms
