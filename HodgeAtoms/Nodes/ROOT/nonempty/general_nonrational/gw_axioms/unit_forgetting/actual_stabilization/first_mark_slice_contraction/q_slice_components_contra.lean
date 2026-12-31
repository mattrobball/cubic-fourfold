module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.«def».stack_layer.special_point_count
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.first_mark_slice_contraction.q_slice_components_contra_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.isomorphism_over_dvr_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.connected_center_reduction.center_pieces
import Hironaka.Resolution.Algebraic.Kol07.Thm36.ReducedComponents
import Hironaka.Algebra.RegularSmooth.SchemeForms
import Hironaka.Algebra.RegularSmooth.Regular
import Hironaka.Algebra.Local.Regular
import TauCeti.RingTheory.RegularLocalRing.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.ImmersionsAndAffine.SectionGraphClosure
import StacksFrontier.AlgebraicGeometry.Quot.StableReduction.Glueing.RationalTailIso
import StacksFrontier.AlgebraicGeometry.Curves.Models.ContractExceptionalComponentFibre
import StacksFrontier.AlgebraicGeometry.Curves.Models.ReducedFibreGenusEquality
import StacksFrontier.Topology.Dimension.LocalDimensionComponents
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.ReducedOfStalkUnit
import StacksFrontier.AlgebraicGeometry.Intersection.ProperIntersections.PreimageDimension
import StacksFrontier.AlgebraicGeometry.Curves.ComplementaryCurve.ComponentComplementaryDegree
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.IrreducibleComponentStalk
import StacksFrontier.AlgebraicGeometry.Chow.RelativeDimension
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import StacksFrontier.AlgebraicGeometry.NodalContraction.DvrStalk
import StacksFrontier.RingTheory.DiscreteValuationRing.Inertia.InvariantRing

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- A forgotten-mark contraction whose exceptional component carries two attachment points
cannot have a smooth point of the target as the image of that component. The two attachment
points give two branches of the target at the image point, so its local ring is not a domain,
while a smooth point of a curve has a regular local ring, which is a domain. -/
@[blueprint "first_mark_slice_contraction.q_slice_components.contra"]
theorem not_mem_smoothLocus_of_contraction_two_attachments
    {S V : Scheme.{0}} {q : V ⟶ S} {n : ℕ} (hn : 1 ≤ n)
    {F : PrestableMap q n} {G : PrestableMap q (n - 1)}
    {r : F.curve.total ⟶ G.curve.total} (hbase : r ≫ G.curve.toBase = F.curve.toBase)
    (hgenus : GenusZero F.curve.toBase) (hgenusG : GenusZero G.curve.toBase)
    (hfiber : IsForgottenMarkFiberContraction F G ⟨0, hn⟩ r hbase)
    (K : Type) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S)
    {E : Set (F.pullback t).curve.total}
    (hEcontr : (F.pullback t).IsContractedComponent E)
    (hmarkE : {(F.curve.pullback t).marking ⟨0, hn⟩ (IsLocalRing.closedPoint K)} ⊆ E)
    (hcount : specialPointCount (F.pullback t).curve
      hEcontr.mem_irreducibleComponents.1.genericPoint = 3)
    {p : (G.pullback t).curve.total}
    (hp : IsClosed ({p} : Set (G.pullback t).curve.total))
    (hpre : pullback.map F.curve.toBase t G.curve.toBase t r (𝟙 _) (𝟙 _)
      (by simpa using hbase.symm) (by simp) ⁻¹' ({p} : Set (G.pullback t).curve.total) = E)
    (hsub : (pullback.map F.curve.toBase t G.curve.toBase t r (𝟙 _) (𝟙 _)
      (by simpa using hbase.symm) (by simp) '' E).Subsingleton)
    (hisoU : IsIso (pullback.snd (pullback.map F.curve.toBase t G.curve.toBase t r (𝟙 _) (𝟙 _)
      (by simpa using hbase.symm) (by simp))
      (show (G.curve.pullback t).total.Opens from
        ⟨({p}ᶜ : Set (G.curve.pullback t).total), hp.isOpen_compl⟩).ι))
    (h2 : (E ∩ ⋃ Z : {Z : Set (F.pullback t).curve.total //
      Z ∈ irreducibleComponents (F.pullback t).curve.total ∧ Z ≠ E}, Z.1).ncard = 2) :
    p ∉ (G.curve.pullback t).toBase.smoothLocus := by
  classical
  intro hpsmooth
  let Ft : Scheme.{0} := (F.pullback t).curve.total
  let Gt : Scheme.{0} := (G.pullback t).curve.total
  let rT : Ft ⟶ Gt := pullback.map F.curve.toBase t G.curve.toBase t r (𝟙 _) (𝟙 _)
    (by simpa using hbase.symm) (by simp)
  have hFnodal :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.prestableFamily_geometricFiber_nodal
      (π := F.curve.toBase) K t
  have hGnodal :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.prestableFamily_geometricFiber_nodal
      (π := G.curve.toBase) K t
  haveI hFred : IsReduced Ft := hFnodal.1
  haveI hGred : IsReduced Gt := hGnodal.1
  have hFdim : ∀ Z ∈ irreducibleComponents Ft, topologicalKrullDim {x : Ft // x ∈ Z} = 1 :=
    hFnodal.2.1
  have hGdim : ∀ Z ∈ irreducibleComponents Gt, topologicalKrullDim {x : Gt // x ∈ Z} = 1 :=
    hGnodal.2.1
  haveI : PrestableFamily (F.curve.pullback t).toBase :=
    PrestableFamily.pullback_snd F.curve.toBase t
  haveI : PrestableFamily (G.curve.pullback t).toBase :=
    PrestableFamily.pullback_snd G.curve.toBase t
  haveI : IsProper (F.curve.pullback t).toBase := PrestableFamily.toIsProper
  haveI : IsProper (G.curve.pullback t).toBase := PrestableFamily.toIsProper
  haveI : IsSeparated (F.curve.pullback t).toBase := IsProper.toIsSeparated
  haveI : IsSeparated (G.curve.pullback t).toBase := IsProper.toIsSeparated
  haveI : LocallyOfFiniteType (F.curve.pullback t).toBase := IsProper.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (G.curve.pullback t).toBase := IsProper.toLocallyOfFiniteType
  haveI hFnoeth : IsNoetherian Ft :=
    @Stacks.AlgebraicGeometry.isNoetherian_of_isProper K _ Ft (F.curve.pullback t).toBase
      (inferInstance : IsProper (F.curve.pullback t).toBase)
  haveI hGnoeth : IsNoetherian Gt :=
    @Stacks.AlgebraicGeometry.isNoetherian_of_isProper K _ Gt (G.curve.pullback t).toBase
      (inferInstance : IsProper (G.curve.pullback t).toBase)
  haveI hT0Ft : T0Space Ft := (Stacks.Chow.scheme_t0Space_and_quasiSober Ft).1
  haveI hQSFt : QuasiSober Ft := (Stacks.Chow.scheme_t0Space_and_quasiSober Ft).2
  haveI hT0Gt : T0Space Gt := (Stacks.Chow.scheme_t0Space_and_quasiSober Gt).1
  haveI hQSGt : QuasiSober Gt := (Stacks.Chow.scheme_t0Space_and_quasiSober Gt).2
  have hpreT : rT ⁻¹' ({p} : Set Gt) = E := hpre
  have hrT_toBase : rT ≫ (G.curve.pullback t).toBase = (F.curve.pullback t).toBase := by
    rw [PointedPrestableFamily.pullback_toBase, PointedPrestableFamily.pullback_toBase]
    exact Stacks.CategoryTheory.Limits.pullback.map_snd F.curve.toBase t G.curve.toBase t r
      (𝟙 _) (𝟙 _) (by simpa using hbase.symm) (by simp)
  haveI hrTproper : IsProper rT := by
    have hcomp : IsProper (rT ≫ (G.curve.pullback t).toBase) := by
      rw [hrT_toBase]
      exact (inferInstance : IsProper (F.curve.pullback t).toBase)
    have hsep : IsSeparated (G.curve.pullback t).toBase :=
      @IsProper.toIsSeparated _ _ _ (inferInstance : IsProper (G.curve.pullback t).toBase)
    exact @IsProper.of_comp _ _ _ rT (G.curve.pullback t).toBase hcomp hsep
  have hE_mem : E ∈ irreducibleComponents Ft := hEcontr.mem_irreducibleComponents
  have hE_closed : IsClosed E := isClosed_of_mem_irreducibleComponents E hE_mem
  have hrE : ∀ x : Ft, x ∈ E → rT x = p := by
    intro x hx
    have hx' : x ∈ rT ⁻¹' ({p} : Set Gt) := by rw [hpreT]; exact hx
    exact Set.mem_singleton_iff.mp hx'
  obtain ⟨q1, q2, hq12, hS_eq⟩ := (Set.ncard_eq_two).mp h2
  have hq1S : q1 ∈ E ∩ ⋃ Z : {Z : Set Ft //
      Z ∈ irreducibleComponents Ft ∧ Z ≠ E}, Z.1 := by
    rw [hS_eq]; exact Set.mem_insert _ _
  have hq2S : q2 ∈ E ∩ ⋃ Z : {Z : Set Ft //
      Z ∈ irreducibleComponents Ft ∧ Z ≠ E}, Z.1 := by
    rw [hS_eq]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hq1E : q1 ∈ E := hq1S.1
  have hq2E : q2 ∈ E := hq2S.1
  obtain ⟨⟨Z1, hZ1mem, hZ1ne⟩, hq1Z1⟩ := Set.mem_iUnion.mp hq1S.2
  obtain ⟨⟨Z2, hZ2mem, hZ2ne⟩, hq2Z2⟩ := Set.mem_iUnion.mp hq2S.2
  haveI hGreg : IsRegularLocalRing (Gt.presheaf.stalk p) :=
    (AlgebraicGeometry.Scheme.isRegularAt_iff).mp
      (AlgebraicGeometry.Scheme.isRegularAt_of_mem_smoothLocus (G.curve.pullback t).toBase hpsmooth)
  haveI hGdom : IsDomain (Gt.presheaf.stalk p) :=
    IsLocalRing.isDomain_of_isRegularLocalRing (Gt.presheaf.stalk p)
  -- The open complement of p and its preimage in the source.
  let U : Gt.Opens := ⟨({p}ᶜ : Set Gt), hp.isOpen_compl⟩
  let V : Ft.Opens := rT ⁻¹ᵁ U
  have hV_carrier : (V : Set Ft) = (Eᶜ : Set Ft) := by
    ext x
    change (rT x ∈ ({p}ᶜ : Set Gt)) ↔ x ∈ (Eᶜ : Set Ft)
    constructor
    · intro hx hxE
      have hxp : x ∈ rT ⁻¹' ({p} : Set Gt) := by rwa [hpreT]
      exact hx (Set.mem_singleton_iff.mp hxp)
    · intro hxE hx
      apply hxE
      rw [← hpreT]
      exact hx
  have hrangeV : Set.range V.ι = (Eᶜ : Set Ft) := by
    rw [Scheme.Opens.range_ι]
    exact hV_carrier
  haveI hIsoRestrict : IsIso (rT ∣_ U) :=
    (Stacks.AlgebraicGeometry.isIso_morphismRestrict_iff_isIso_pullback_snd rT U).mpr hisoU
  have hZ1_ec : (Z1 ∩ (Eᶜ : Set Ft)).Nonempty := by
    have hnotsub : ¬ Z1 ⊆ E := fun hsub =>
      hZ1ne (Stacks.Curves.eq_of_mem_irreducibleComponents_subset hZ1mem hE_mem hsub)
    obtain ⟨x, hxZ1, hxE⟩ := Set.not_subset.mp hnotsub
    exact ⟨x, hxZ1, hxE⟩
  have hZ1_inter_V : (Z1 ∩ Set.range V.ι).Nonempty := by
    rwa [hrangeV]
  have hZ1_closure : closure (V.ι '' (V.ι ⁻¹' Z1)) = Z1 := by
    have himg : V.ι '' (V.ι ⁻¹' Z1) = Z1 ∩ (Eᶜ : Set Ft) := by
      rw [Set.image_preimage_eq_inter_range, hrangeV]
    rw [himg]
    apply Set.Subset.antisymm
    · exact closure_minimal Set.inter_subset_left
        (isClosed_of_mem_irreducibleComponents Z1 hZ1mem)
    · intro x hxZ1
      rw [mem_closure_iff]
      intro O hO hxO
      have h1 : (Z1 ∩ O).Nonempty := ⟨x, hxZ1, hxO⟩
      have h2 := hZ1mem.1.2 O (Eᶜ : Set Ft) hO hE_closed.isOpen_compl h1 hZ1_ec
      obtain ⟨w, hwZ1, hwO, hwEc⟩ := h2
      exact ⟨w, hwO, hwZ1, hwEc⟩
  have hVZ1 : V.ι ⁻¹' Z1 ∈ irreducibleComponents V.toScheme :=
    preimage_mem_irreducibleComponents hZ1mem V.ι.isOpenEmbedding hZ1_inter_V
  let C1 : Set U.toScheme := (rT ∣_ U) '' (V.ι ⁻¹' Z1)
  have hC1mem : C1 ∈ irreducibleComponents U.toScheme :=
    Stacks.AlgebraicGeometry.image_mem_irreducibleComponents_of_isIso (rT ∣_ U) hVZ1
  let Wset : Set Gt := closure (U.ι '' C1)
  have hWmem : Wset ∈ irreducibleComponents Gt :=
    Stacks.closure_image_mem_irreducibleComponents_of_isOpenEmbedding
      (f := fun u : U.toScheme => U.ι u) U.ι.isOpenEmbedding hC1mem
  have hUimg_eq1 : U.ι '' C1 = rT '' (V.ι '' (V.ι ⁻¹' Z1)) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨v, hv, rfl⟩ := hu
      refine ⟨V.ι v, ⟨v, hv, rfl⟩, ?_⟩
      exact (congrArg (fun f : V.toScheme ⟶ Gt => f v) (morphismRestrict_ι rT U)).symm
    · rintro ⟨x, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨(rT ∣_ U) v, ⟨v, hv, rfl⟩, ?_⟩
      exact congrArg (fun f : V.toScheme ⟶ Gt => f v) (morphismRestrict_ι rT U)
  have hpW : p ∈ Wset := by
    have hq1_closure : q1 ∈ closure (V.ι '' (V.ι ⁻¹' Z1)) := by
      rw [hZ1_closure]; exact hq1Z1
    have hrq1 : rT q1 = p := hrE q1 hq1E
    have hpimg : p ∈ rT.base '' closure (V.ι '' (V.ι ⁻¹' Z1)) :=
      ⟨q1, hq1_closure, hrq1⟩
    have hp_closure : p ∈ closure (rT '' (V.ι '' (V.ι ⁻¹' Z1))) :=
      image_closure_subset_closure_image rT.continuous hpimg
    change p ∈ closure (U.ι '' C1)
    rw [hUimg_eq1]
    exact hp_closure
  -- The same construction for the second component meeting E.
  have hZ2_ec : (Z2 ∩ (Eᶜ : Set Ft)).Nonempty := by
    have hnotsub : ¬ Z2 ⊆ E := fun hsub =>
      hZ2ne (Stacks.Curves.eq_of_mem_irreducibleComponents_subset hZ2mem hE_mem hsub)
    obtain ⟨x, hxZ2, hxE⟩ := Set.not_subset.mp hnotsub
    exact ⟨x, hxZ2, hxE⟩
  have hZ2_inter_V : (Z2 ∩ Set.range V.ι).Nonempty := by
    rwa [hrangeV]
  have hZ2_closure : closure (V.ι '' (V.ι ⁻¹' Z2)) = Z2 := by
    have himg : V.ι '' (V.ι ⁻¹' Z2) = Z2 ∩ (Eᶜ : Set Ft) := by
      rw [Set.image_preimage_eq_inter_range, hrangeV]
    rw [himg]
    apply Set.Subset.antisymm
    · exact closure_minimal Set.inter_subset_left
        (isClosed_of_mem_irreducibleComponents Z2 hZ2mem)
    · intro x hxZ2
      rw [mem_closure_iff]
      intro O hO hxO
      have h1 : (Z2 ∩ O).Nonempty := ⟨x, hxZ2, hxO⟩
      have h2 := hZ2mem.1.2 O (Eᶜ : Set Ft) hO hE_closed.isOpen_compl h1 hZ2_ec
      obtain ⟨w, hwZ2, hwO, hwEc⟩ := h2
      exact ⟨w, hwO, hwZ2, hwEc⟩
  have hVZ2 : V.ι ⁻¹' Z2 ∈ irreducibleComponents V.toScheme :=
    preimage_mem_irreducibleComponents hZ2mem V.ι.isOpenEmbedding hZ2_inter_V
  let C2 : Set U.toScheme := (rT ∣_ U) '' (V.ι ⁻¹' Z2)
  have hC2mem : C2 ∈ irreducibleComponents U.toScheme :=
    Stacks.AlgebraicGeometry.image_mem_irreducibleComponents_of_isIso (rT ∣_ U) hVZ2
  let W2set : Set Gt := closure (U.ι '' C2)
  have hW2mem : W2set ∈ irreducibleComponents Gt :=
    Stacks.closure_image_mem_irreducibleComponents_of_isOpenEmbedding
      (f := fun u : U.toScheme => U.ι u) U.ι.isOpenEmbedding hC2mem
  have hUimg_eq2 : U.ι '' C2 = rT '' (V.ι '' (V.ι ⁻¹' Z2)) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨v, hv, rfl⟩ := hu
      refine ⟨V.ι v, ⟨v, hv, rfl⟩, ?_⟩
      exact (congrArg (fun f : V.toScheme ⟶ Gt => f v) (morphismRestrict_ι rT U)).symm
    · rintro ⟨x, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨(rT ∣_ U) v, ⟨v, hv, rfl⟩, ?_⟩
      exact congrArg (fun f : V.toScheme ⟶ Gt => f v) (morphismRestrict_ι rT U)
  have hpW2 : p ∈ W2set := by
    have hq2_closure : q2 ∈ closure (V.ι '' (V.ι ⁻¹' Z2)) := by
      rw [hZ2_closure]; exact hq2Z2
    have hrq2 : rT q2 = p := hrE q2 hq2E
    have hpimg : p ∈ rT.base '' closure (V.ι '' (V.ι ⁻¹' Z2)) :=
      ⟨q2, hq2_closure, hrq2⟩
    have hp_closure : p ∈ closure (rT '' (V.ι '' (V.ι ⁻¹' Z2))) :=
      image_closure_subset_closure_image rT.continuous hpimg
    change p ∈ closure (U.ι '' C2)
    rw [hUimg_eq2]
    exact hp_closure
  -- At the smooth point p there is a unique component of Gt.
  have huniq : ∀ Vset : Set Gt, Vset ∈ irreducibleComponents Gt → p ∈ Vset → Vset = Wset := by
    intro Vset hV hpV
    have h := Stacks.AlgebraicGeometry.eq_of_mem_irreducibleComponents_of_isDomain_stalk
      (Y := Gt) p (Z₁ := ⟨Vset, hV⟩) (Z₂ := ⟨Wset, hWmem⟩) hpV hpW
    exact congrArg Subtype.val h
  have hW_eq : Wset = W2set := (huniq W2set hW2mem hpW2).symm
  have hC_eq : C1 = C2 := by
    have hpre1 : C1 = U.ι ⁻¹' Wset := by
      have himg_eq : (U.ι '' C1 : Set Gt) = (Subtype.val '' C1 : Set Gt) := by
        ext x
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact ⟨u, hu, Scheme.Opens.ι_apply U u⟩
        · rintro ⟨u, hu, rfl⟩
          exact ⟨u, hu, (Scheme.Opens.ι_apply U u).symm⟩
      have hW : Wset = closure (Subtype.val '' C1 : Set Gt) := by
        change closure (U.ι '' C1) = closure (Subtype.val '' C1)
        rw [himg_eq]
      have h1 : (U.ι '' C1 : Set Gt) = Wset ∩ (U : Set Gt) := by
        rw [hW, himg_eq]
        exact Stacks.image_eq_inter_closure_image_of_mem_irreducibleComponents hC1mem
      ext u
      constructor
      · intro hu
        have hmem : U.ι u ∈ (U.ι '' C1 : Set Gt) := ⟨u, hu, rfl⟩
        rw [h1] at hmem
        exact hmem.1
      · intro hu
        have hmem : U.ι u ∈ (U.ι '' C1 : Set Gt) := by
          rw [h1]
          exact ⟨hu, u.property⟩
        obtain ⟨v, hv, hv_eq⟩ := hmem
        have hvu : v = u := by
          apply Subtype.ext
          exact (Scheme.Opens.ι_apply U v).symm.trans (hv_eq.trans (Scheme.Opens.ι_apply U u))
        simpa [hvu] using hv
    have hpre2 : C2 = U.ι ⁻¹' W2set := by
      have himg_eq : (U.ι '' C2 : Set Gt) = (Subtype.val '' C2 : Set Gt) := by
        ext x
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact ⟨u, hu, Scheme.Opens.ι_apply U u⟩
        · rintro ⟨u, hu, rfl⟩
          exact ⟨u, hu, (Scheme.Opens.ι_apply U u).symm⟩
      have hW : W2set = closure (Subtype.val '' C2 : Set Gt) := by
        change closure (U.ι '' C2) = closure (Subtype.val '' C2)
        rw [himg_eq]
      have h2 : (U.ι '' C2 : Set Gt) = W2set ∩ (U : Set Gt) := by
        rw [hW, himg_eq]
        exact Stacks.image_eq_inter_closure_image_of_mem_irreducibleComponents hC2mem
      ext u
      constructor
      · intro hu
        have hmem : U.ι u ∈ (U.ι '' C2 : Set Gt) := ⟨u, hu, rfl⟩
        rw [h2] at hmem
        exact hmem.1
      · intro hu
        have hmem : U.ι u ∈ (U.ι '' C2 : Set Gt) := by
          rw [h2]
          exact ⟨hu, u.property⟩
        obtain ⟨v, hv, hv_eq⟩ := hmem
        have hvu : v = u := by
          apply Subtype.ext
          exact (Scheme.Opens.ι_apply U v).symm.trans (hv_eq.trans (Scheme.Opens.ι_apply U u))
        simpa [hvu] using hv
    rw [hpre1, hpre2, hW_eq]
  have hpre_eq : V.ι ⁻¹' Z1 = V.ι ⁻¹' Z2 := by
    have hinjR : Function.Injective (rT ∣_ U) := by
      intro a b hab
      have h := (Scheme.homeoOfIso (asIso (rT ∣_ U))).injective
        (by simpa [Scheme.homeoOfIso_apply] using hab)
      exact h
    have hCeq : (rT ∣_ U) '' (V.ι ⁻¹' Z1) = (rT ∣_ U) '' (V.ι ⁻¹' Z2) := hC_eq
    ext v
    constructor
    · intro hv
      have hmem : (rT ∣_ U) v ∈ (rT ∣_ U) '' (V.ι ⁻¹' Z2) := by
        have hmem1 : (rT ∣_ U) v ∈ C1 := ⟨v, hv, rfl⟩
        rwa [hC_eq] at hmem1
      obtain ⟨w, hw, hvw⟩ := hmem
      have hwv : w = v := hinjR hvw
      rwa [hwv] at hw
    · intro hv
      have hmem : (rT ∣_ U) v ∈ (rT ∣_ U) '' (V.ι ⁻¹' Z1) := by
        have hmem2 : (rT ∣_ U) v ∈ C2 := ⟨v, hv, rfl⟩
        rwa [← hC_eq] at hmem2
      obtain ⟨w, hw, hvw⟩ := hmem
      have hwv : w = v := hinjR hvw
      rwa [hwv] at hw
  have hZ_eq : Z1 = Z2 := by
    calc Z1 = closure (V.ι '' (V.ι ⁻¹' Z1)) := hZ1_closure.symm
      _ = closure (V.ι '' (V.ι ⁻¹' Z2)) := by rw [hpre_eq]
      _ = Z2 := hZ2_closure
  have hq2Z1 : q2 ∈ Z1 := by
    rw [hZ_eq]
    exact hq2Z2
  -- The component of p and the component carrying both attachment points.
  let W := Gt.irreducibleComponent Wset hWmem
  let Wι := Gt.irreducibleComponentι Wset hWmem
  let Z := Ft.irreducibleComponent Z1 hZ1mem
  let Zι := Ft.irreducibleComponentι Z1 hZ1mem
  haveI hWint : IsIntegral W :=
    Hironaka.Resolution.isIntegral_irreducibleComponent_of_isReduced (X := Gt) Wset hWmem
  haveI hZint : IsIntegral Z :=
    Hironaka.Resolution.isIntegral_irreducibleComponent_of_isReduced (X := Ft) Z1 hZ1mem
  have hZ1_range : Set.range Zι = Z1 :=
    Stacks.AlgebraicGeometry.range_irreducibleComponentι Ft Z1 hZ1mem
  have hW_range : Set.range Wι = Wset :=
    Stacks.AlgebraicGeometry.range_irreducibleComponentι Gt Wset hWmem
  have hmem_Wset_of_mem : ∀ x : Ft, x ∈ Z1 → rT x ∈ Wset := by
    intro x hxZ1
    by_cases hxE : x ∈ E
    · rw [hrE x hxE]
      exact hpW
    · have hxV : x ∈ (V : Set Ft) := by
        rw [hV_carrier]
        exact hxE
      let xV : V.toScheme := ⟨x, hxV⟩
      have hxVpre : xV ∈ V.ι ⁻¹' Z1 := by
        show V.ι xV ∈ Z1
        rw [Scheme.Opens.ι_apply]
        exact hxZ1
      have hCmem : (rT ∣_ U) xV ∈ C1 := ⟨xV, hxVpre, rfl⟩
      have hmem : U.ι ((rT ∣_ U) xV) ∈ Wset :=
        subset_closure ⟨(rT ∣_ U) xV, hCmem, rfl⟩
      have hrel : U.ι ((rT ∣_ U) xV) = rT x := by
        have h := congrArg (fun f : V.toScheme ⟶ Gt => f xV) (morphismRestrict_ι rT U)
        rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h
        rw [Scheme.Opens.ι_apply (rT ⁻¹ᵁ U) xV] at h
        exact h
      rw [← hrel]
      exact hmem
  have hrange_subset : Set.range (Zι ≫ rT) ⊆ Set.range Wι := by
    rw [hW_range]
    rintro _ ⟨z, rfl⟩
    have hzZ1 : Zι z ∈ Z1 := by
      have hz : Zι z ∈ Set.range Zι := ⟨z, rfl⟩
      rwa [hZ1_range] at hz
    exact hmem_Wset_of_mem (Zι z) hzZ1
  obtain ⟨h, hfac⟩ :=
    Stacks.AlgebraicGeometry.exists_lift_of_isClosedImmersion Wι (Zι ≫ rT) hrange_subset
  have hproper : IsProper h := by
    haveI : IsProper (Zι ≫ rT) := inferInstance
    haveI : IsProper (h ≫ Wι) := by rwa [hfac]
    haveI : IsSeparated Wι := inferInstance
    exact IsProper.of_comp h Wι
  -- Generic points and the birational comparison.
  let ηZ : Ft := hZ1mem.1.genericPoint
  let ηW : Gt := hWmem.1.genericPoint
  have hηZ_gen : IsGenericPoint ηZ Z1 :=
    hZ1mem.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z1 hZ1mem)
  have hηW_gen : IsGenericPoint ηW Wset :=
    hWmem.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Wset hWmem)
  have hηZ_notE : ηZ ∉ E := by
    intro hηE
    have hsub : Z1 ⊆ E := by
      rw [← hηZ_gen.def]
      exact closure_minimal (by simpa using hηE) hE_closed
    exact hZ1ne (Stacks.Curves.eq_of_mem_irreducibleComponents_subset hZ1mem hE_mem hsub)
  have hrTηZ : rT ηZ = ηW := by
    have hgenImage : IsGenericPoint (rT ηZ) (closure (rT '' Z1)) :=
      hηZ_gen.image rT.continuous
    have hsub1 : rT '' Z1 ⊆ Wset := by
      rintro _ ⟨x, hxZ1, rfl⟩
      exact hmem_Wset_of_mem x hxZ1
    have hsub2 : Wset ⊆ closure (rT '' Z1) := by
      change closure (U.ι '' C1) ⊆ closure (rT '' Z1)
      rw [hUimg_eq1]
      apply closure_mono
      rintro _ ⟨u, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨V.ι v, hv, rfl⟩
    have hcl : closure (rT '' Z1) = Wset :=
      Set.Subset.antisymm
        (closure_minimal hsub1 (isClosed_of_mem_irreducibleComponents Wset hWmem)) hsub2
    rw [hcl] at hgenImage
    exact IsGenericPoint.eq hgenImage hηW_gen
  have hZι_gen : Zι (genericPoint Z) = ηZ := by
    have hImage : IsGenericPoint (Zι (genericPoint Z)) (closure (Zι '' Set.univ)) :=
      (genericPoint_spec Z).image Zι.continuous
    have hcl : closure (Zι '' (Set.univ : Set Z)) = Z1 := by
      rw [Set.image_univ, hZ1_range, (isClosed_of_mem_irreducibleComponents Z1 hZ1mem).closure_eq]
    rw [hcl] at hImage
    exact IsGenericPoint.eq hImage hηZ_gen
  have hZι_point_pre : Zι (genericPoint Z) ∈ (rT ⁻¹ᵁ U : Ft.Opens) := by
    change Zι (genericPoint Z) ∈ (V : Set Ft)
    rw [hV_carrier, hZι_gen]
    exact hηZ_notE
  let Zι_pre : (rT ⁻¹ᵁ U : Ft.Opens) := ⟨Zι (genericPoint Z), hZι_point_pre⟩
  haveI hrTstalk_Zι : IsIso (rT.stalkMap (Zι (genericPoint Z))) :=
    HodgeAtoms.isIso_stalkMap_of_isIso_restrict rT U Zι_pre
  haveI hZstalk : IsIso (Zι.stalkMap (genericPoint Z)) :=
    isIso_stalkMap_irreducibleComponent_genericPoint Z1 hZ1mem
  have hWι_gen : Wι (genericPoint W) = ηW := by
    have hImage : IsGenericPoint (Wι (genericPoint W)) (closure (Wι '' Set.univ)) :=
      (genericPoint_spec W).image Wι.continuous
    have hcl : closure (Wι '' (Set.univ : Set W)) = Wset := by
      rw [Set.image_univ, hW_range,
        (isClosed_of_mem_irreducibleComponents Wset hWmem).closure_eq]
    rw [hcl] at hImage
    exact IsGenericPoint.eq hImage hηW_gen
  have hgen : h.base (genericPoint Z) = genericPoint W := by
    have heq := congrArg (fun f : Z ⟶ Gt => f.base (genericPoint Z)) hfac
    have hWι_inj : Function.Injective Wι := Wι.isClosedEmbedding.injective
    apply hWι_inj
    calc Wι (h.base (genericPoint Z)) = (h ≫ Wι).base (genericPoint Z) := rfl
      _ = (Zι ≫ rT).base (genericPoint Z) := heq
      _ = rT (Zι (genericPoint Z)) := rfl
      _ = rT ηZ := by rw [hZι_gen]
      _ = ηW := hrTηZ
      _ = Wι (genericPoint W) := hWι_gen.symm
  have hηW_open : ηW ∈ Gt.irreducibleComponentOpen Wset := by
    simp only [AlgebraicGeometry.Scheme.irreducibleComponentOpen, Set.mem_compl_iff, Set.mem_sUnion]
    rintro ⟨Vset, hV, hηV⟩
    have hclosed : IsClosed Vset := isClosed_of_mem_irreducibleComponents Vset hV.1
    have hsub : Wset ⊆ Vset := by
      rw [← hηW_gen.def]
      exact closure_minimal (by simpa using hηV) hclosed
    have hVne : Vset ≠ Wset := by simpa using hV.2
    exact hVne (Stacks.Curves.eq_of_mem_irreducibleComponents_subset hWmem hV.1 hsub).symm
  obtain ⟨zW, hzW_map, hzW_bij⟩ :=
    Stacks.AlgebraicGeometry.exists_bijective_stalkMap_irreducibleComponentι
      Gt Wset hWmem ηW hηW_open
  have hzW_eq : zW = h.base (genericPoint Z) := by
    apply Wι.isClosedEmbedding.injective
    rw [hzW_map, hgen, hWι_gen]
  subst zW
  haveI hWstalk_at : IsIso (Wι.stalkMap (h.base (genericPoint Z))) :=
    (CategoryTheory.ConcreteCategory.isIso_iff_bijective
      (Wι.stalkMap (h.base (genericPoint Z)))).mpr hzW_bij
  have hbir : IsIso (h.stalkMap (genericPoint Z)) := by
    have hcongr := Scheme.Hom.stalkMap_congr_hom (h ≫ Wι) (Zι ≫ rT) hfac (genericPoint Z)
    haveI hcomp_iso : IsIso ((Zι ≫ rT).stalkMap (genericPoint Z)) := by
      rw [Scheme.Hom.stalkMap_comp]
      exact IsIso.comp_isIso' hrTstalk_Zι hZstalk
    haveI hiso_hWι : IsIso ((h ≫ Wι).stalkMap (genericPoint Z)) := by
      rw [hcongr]
      infer_instance
    have hcomp_eq := Scheme.Hom.stalkMap_comp h Wι (genericPoint Z)
    haveI : IsIso (Wι.stalkMap (h.base (genericPoint Z)) ≫ h.stalkMap (genericPoint Z)) := by
      rw [← hcomp_eq]
      exact hiso_hWι
    exact IsIso.of_isIso_comp_left (Wι.stalkMap (h.base (genericPoint Z)))
      (h.stalkMap (genericPoint Z))
  -- The local ring of Gt at p is a discrete valuation ring.
  have hdimGt : ringKrullDim (Gt.presheaf.stalk p) = 1 := by
    have hdimW : topologicalKrullDim Wset = 1 := hGdim Wset hWmem
    have hpow :=
      @Stacks.AlgebraicGeometry.topologicalKrullDim_eq_ringKrullDim_stalk_of_unique_irreducibleComponent
        K _ Gt (G.curve.pullback t).toBase
        (inferInstance : LocallyOfFiniteType (G.curve.pullback t).toBase)
        Wset hWmem p hpW hp huniq
    rw [← hpow]
    exact hdimW
  have hGtDVR : IsDiscreteValuationRing (Gt.presheaf.stalk p) :=
    (TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one).mpr hdimGt
  haveI : IsDiscreteValuationRing (Gt.presheaf.stalk p) := hGtDVR
  have hp_open : p ∈ Gt.irreducibleComponentOpen Wset := by
    simp only [AlgebraicGeometry.Scheme.irreducibleComponentOpen, Set.mem_compl_iff, Set.mem_sUnion]
    rintro ⟨Vset, hV, hpV⟩
    have hVmem : Vset ∈ irreducibleComponents Gt := hV.1
    have hVne : Vset ≠ Wset := by simpa using hV.2
    exact hVne (huniq Vset hVmem hpV)
  obtain ⟨yW, hyW_map, hyW_bij⟩ :=
    Stacks.AlgebraicGeometry.exists_bijective_stalkMap_irreducibleComponentι
      Gt Wset hWmem p hp_open
  have hGdom_at : IsDomain (Gt.presheaf.stalk (Wι yW)) := by
    rwa [hyW_map]
  haveI : IsDomain (Gt.presheaf.stalk (Wι yW)) := hGdom_at
  let eGtStalk : Gt.presheaf.stalk p ≃+* Gt.presheaf.stalk (Wι yW) :=
    (Gt.presheaf.stalkCongr (Inseparable.of_eq hyW_map.symm)).commRingCatIsoToRingEquiv
  have hGtDVR_at : IsDiscreteValuationRing (Gt.presheaf.stalk (Wι yW)) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
      (A := Gt.presheaf.stalk p) (B := Gt.presheaf.stalk (Wι yW))
      (E := Gt.presheaf.stalk p ≃+* Gt.presheaf.stalk (Wι yW)) eGtStalk
  haveI : IsDiscreteValuationRing (Gt.presheaf.stalk (Wι yW)) := hGtDVR_at
  have eW : Gt.presheaf.stalk (Wι yW) ≃+* W.presheaf.stalk yW :=
    RingEquiv.ofBijective ((Wι.stalkMap yW).hom) hyW_bij
  haveI : IsDiscreteValuationRing (W.presheaf.stalk yW) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing eW
  have hp_ne_ηW : p ≠ ηW := by
    intro hpη
    have hWset_singleton : Wset = {p} := by
      apply Set.Subset.antisymm
      · rw [← hηW_gen.def, ← hpη]
        exact hp.closure_eq.subset
      · intro x hx
        rw [Set.mem_singleton_iff] at hx
        rw [hx]
        exact hpW
    haveI : Subsingleton {x : Gt // x ∈ Wset} := by
      refine ⟨fun a b => Subtype.ext ?_⟩
      have ha : (a : Gt) = p := by
        have hmem : (a : Gt) ∈ ({p} : Set Gt) := hWset_singleton ▸ a.2
        exact Set.mem_singleton_iff.mp hmem
      have hb : (b : Gt) = p := by
        have hmem : (b : Gt) ∈ ({p} : Set Gt) := hWset_singleton ▸ b.2
        exact Set.mem_singleton_iff.mp hmem
      exact ha.trans hb.symm
    haveI : Nonempty {x : Gt // x ∈ Wset} := ⟨⟨p, hpW⟩⟩
    have h0 := Stacks.AlgebraicGeometry.topologicalKrullDim_eq_zero_of_subsingleton
      (Y := {x : Gt // x ∈ Wset})
    have h1 := hGdim Wset hWmem
    rw [h0] at h1
    norm_num at h1
  have hyW_ne_gen : yW ≠ genericPoint W := by
    intro hy
    apply hp_ne_ηW
    calc p = Wι yW := hyW_map.symm
      _ = Wι (genericPoint W) := by rw [hy]
      _ = ηW := hWι_gen
  haveI : IsProper h := hproper
  have hisoBase : IsIso (pullback.snd h (W.fromSpecStalk yW)) :=
    HodgeAtoms.Stack.birational_algSpace_codimension_one_open_isomorphism_over_dvr_point
      W Z h hgen hbir yW
  have hfiber_sub : (h ⁻¹' {yW} : Set Z).Subsingleton :=
    fiber_subsingleton_of_birational_isIso_pullback_fromSpecStalk h hgen yW hyW_ne_gen hisoBase
  have hq1_range : q1 ∈ Set.range Zι := by
    rw [hZ1_range]; exact hq1Z1
  have hq2_range : q2 ∈ Set.range Zι := by
    rw [hZ1_range]; exact hq2Z1
  obtain ⟨z1, hz1map⟩ := hq1_range
  obtain ⟨z2, hz2map⟩ := hq2_range
  have hhz1 : h.base z1 = yW := by
    have heq := congrArg (fun f : Z ⟶ Gt => f.base z1) hfac
    have hWι_inj : Function.Injective Wι := Wι.isClosedEmbedding.injective
    apply hWι_inj
    calc Wι (h.base z1) = (h ≫ Wι).base z1 := rfl
      _ = (Zι ≫ rT).base z1 := heq
      _ = rT (Zι z1) := rfl
      _ = rT q1 := by rw [hz1map]
      _ = p := hrE q1 hq1E
      _ = Wι yW := hyW_map.symm
  have hhz2 : h.base z2 = yW := by
    have heq := congrArg (fun f : Z ⟶ Gt => f.base z2) hfac
    have hWι_inj : Function.Injective Wι := Wι.isClosedEmbedding.injective
    apply hWι_inj
    calc Wι (h.base z2) = (h ≫ Wι).base z2 := rfl
      _ = (Zι ≫ rT).base z2 := heq
      _ = rT (Zι z2) := rfl
      _ = rT q2 := by rw [hz2map]
      _ = p := hrE q2 hq2E
      _ = Wι yW := hyW_map.symm
  have hz12 : z1 ≠ z2 := by
    intro hz
    apply hq12
    rw [← hz1map, ← hz2map, hz]
  have hz1_fiber : z1 ∈ h ⁻¹' {yW} := by simpa using hhz1
  have hz2_fiber : z2 ∈ h ⁻¹' {yW} := by simpa using hhz2
  exact hz12 (hfiber_sub hz1_fiber hz2_fiber)

end HodgeAtoms.Stack
