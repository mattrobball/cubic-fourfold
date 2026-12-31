module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.boundary_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.boundary_map_cartier_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.boundary_map_cartier_global_dual_biprod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme
import StacksFrontier.AlgebraicGeometry.Chow.TensorZeroScheme.DecompositionBaseChange
import StacksFrontier.AlgebraicGeometry.GenericFlatness.ImageBaseChange
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import TauCeti.Algebra.Regular.SMul
import TauCeti.CategoryTheory.Monoidal.Closed.Unit
import TauCeti.CategoryTheory.Monoidal.Closed.Curry
import TauCeti.CategoryTheory.Monoidal.Closed.Basic
import Hironaka.Scheme.ProjectiveBundle.Affine.Defs
import StacksFrontier.AlgebraicGeometry.RelativeSpecEssSurj.Basic
import StacksFrontier.RingTheory.Module.LocallyFree.SheafBridge
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFree.Local
import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.AffineLocalFree
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedForgetColimits

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped AlgebraicGeometry MonoidalCategory

/-- Global Cartier property of the split hyperplane kernel: a closed immersion
over `Z` satisfying the canonical affine chart equation has effective Cartier
kernel, once the module `N` is finite locally free. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.boundary_map_cartier_global"]
theorem HodgeAtoms.deformation_exceptional_bundle_boundary_map_cartier_global
    {Z : Scheme.{0}} (N : Z.Modules)
    (hN : Scheme.Modules.isFiniteLocallyFree Z N)
    [hF : (SheafOfModules.dual N).IsQuasicoherent]
    [hG : (SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules))).IsQuasicoherent]
    (j : Scheme.Modules.projectiveBundle (SheafOfModules.dual N) ⟶
      Scheme.Modules.projectiveBundle
        (SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules))))
    (hj : IsClosedImmersion j)
    (hπ : j ≫ Scheme.Modules.projectiveBundleπ
        (SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules))) =
      Scheme.Modules.projectiveBundleπ (SheafOfModules.dual N))
    (haffine : ∀ U : Z.affineOpens,
      let F : Z.Modules := SheafOfModules.dual N
      let G : Z.Modules := SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules))
      let q := (MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)).app
        (𝟙_ Z.Modules)
      let qU : Γ(G, U.1) →ₗ[Γ(Z, U.1)] Γ(F, U.1) :=
        (q.val.app (Opposite.op U.1)).hom
      ∃ hq : Submodule.span Γ(Z, U) (Set.range qU) = ⊤,
        colimit.ι (projectiveBundleGluingData F).functor U ≫ j =
          affineProjectiveBundle.map (RingHom.id Γ(Z, U)) qU hq ≫
            colimit.ι (projectiveBundleGluingData G).functor U) :
    j.ker.IsEffectiveCartierIdeal := by
  let F : Z.Modules := SheafOfModules.dual N
  let G : Z.Modules := SheafOfModules.dual ((N ⊞ 𝟙_ Z.Modules : Z.Modules))
  haveI : F.IsQuasicoherent := hF
  haveI : G.IsQuasicoherent := hG
  haveI : IsClosedImmersion j := hj
  -- The sheaf isomorphism `G ≅ F ⊞ (𝟙_ Z.Modules)`.
  let q : G ⟶ F := (MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ (𝟙_ Z.Modules))).app (𝟙_ Z.Modules)
  obtain ⟨θ, htan⟩ :=
    HodgeAtoms.deformation_exceptional_bundle_boundary_map_cartier_global_dual_biprod N
  -- Conversion between the two Cartier predicates.
  have hconv : ∀ {Y : Scheme.{0}} {I : Y.IdealSheafData},
      I.IsEffectiveCartierIdeal → I.IsEffectiveCartier := by
    intro Y I h
    have h' : ∀ x : Y, ∃ U : Y.affineOpens, x ∈ U.1 ∧
        ∃ g ∈ nonZeroDivisors Γ(Y, U), I.ideal U = Ideal.span {g} := h
    rw [Scheme.IdealSheafData.isEffectiveCartier_iff]
    intro x
    obtain ⟨U, hxU, g, hg, hgI⟩ := h' x
    exact ⟨U, hxU, g, (TauCeti.isSMulRegular_iff_mem_nonZeroDivisors g).mpr hg, hgI⟩
  suffices hTau : j.ker.IsEffectiveCartier by
    have hTau' := (Scheme.IdealSheafData.isEffectiveCartier_iff j.ker).mp hTau
    show ∀ x : Scheme.Modules.projectiveBundle G,
      ∃ U : (Scheme.Modules.projectiveBundle G).affineOpens, x ∈ U.1 ∧
        ∃ g ∈ nonZeroDivisors Γ(Scheme.Modules.projectiveBundle G, U),
          j.ker.ideal U = Ideal.span {g}
    intro x
    obtain ⟨U, hxU, g, hg, hgI⟩ := hTau' x
    exact ⟨U, hxU, g, (TauCeti.isSMulRegular_iff_mem_nonZeroDivisors g).mp hg, hgI⟩
  apply Scheme.IdealSheafData.isEffectiveCartier_of_forall_exists_isOpenImmersion
  intro x
  -- Trivialize `F` around the image point.
  set z : Z := Scheme.Modules.projectiveBundleπ G x with hzdef
  have hFflf : Scheme.Modules.isFiniteLocallyFree Z F := by
    have hfree : SheafOfModules.IsLocallyFree N := hN.1
    have hpres : SheafOfModules.IsFinitePresentation N := hN.2
    have : SheafOfModules.IsFiniteType N :=
      @SheafOfModules.instIsFiniteTypeOfIsFinitePresentation _ _ _ _ _ _ N hpres
    exact SheafOfModules.isFiniteLocallyFree_ihom_unit (R := Z.sheaf) N
  have hFpoint : Stacks.AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFree F := by
    rw [Stacks.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_iff]
    obtain ⟨q0, hq1, hq2⟩ :=
      (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType F).mp
        hFflf
    exact ⟨q0, hq1, hq2⟩
  obtain ⟨U0, hzU0, I, hIfin, ⟨e0⟩⟩ := hFpoint z
  haveI := hIfin
  obtain ⟨V, hVaff, hzV, hVU⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hzU0
  have hr : Set.range hVaff.fromSpec.base ⊆ Set.range U0.ι.base := by
    rw [← Scheme.Hom.coe_opensRange, hVaff.opensRange_fromSpec, Scheme.Opens.range_ι]
    exact hVU
  obtain ⟨e'⟩ := Stacks.Modules.nonempty_restrictIsoFree_of_range_subset
    U0.ι hVaff.fromSpec F I hr e0
  obtain ⟨bF⟩ := (Stacks.tilde_fixed_free_iff_basis Γ(Z, V) Γ(F, V) I).mp
    ⟨Stacks.Modules.tildeIsoRestrictFromSpec F hVaff ≪≫ e'⟩
  let U : Z.affineOpens := ⟨V, hVaff⟩
  let qU : Γ(G, V) →ₗ[Γ(Z, V)] Γ(F, V) := (q.val.app (op V)).hom
  obtain ⟨hqU, hchartU⟩ := haffine U
  -- Sections over `V`: identify `Γ(G, V)` with `Γ(F, V) × Γ(Z, V)`.
  have happ_comp : ∀ {A B C : Z.Modules} (f : A ⟶ B) (g : B ⟶ C),
      ((f ≫ g).val.app (op V)).hom =
        ((g.val.app (op V)).hom).comp ((f.val.app (op V)).hom) := by
    intro A B C f g
    ext s
    rfl
  have p1 : ∀ a : Γ(F, V), ((biprod.fst : F ⊞ (𝟙_ Z.Modules) ⟶ F).val.app (op V)).hom
      (((biprod.inl : F ⟶ F ⊞ (𝟙_ Z.Modules)).val.app (op V)).hom a) = a := by
    intro a
    exact Stacks.SheafOfModules.biprodFst_inl F (𝟙_ Z.Modules) (op V) a
  have p2 : ∀ b : Γ((𝟙_ Z.Modules), V), ((biprod.fst : F ⊞ (𝟙_ Z.Modules) ⟶ F).val.app (op V)).hom
      (((biprod.inr : (𝟙_ Z.Modules) ⟶ F ⊞ (𝟙_ Z.Modules)).val.app (op V)).hom b) = 0 := by
    intro b
    exact Stacks.SheafOfModules.biprodFst_inr F (𝟙_ Z.Modules) (op V) b
  have p3 : ∀ a : Γ(F, V), ((biprod.snd : F ⊞ (𝟙_ Z.Modules) ⟶ (𝟙_ Z.Modules)).val.app (op V)).hom
      (((biprod.inl : F ⟶ F ⊞ (𝟙_ Z.Modules)).val.app (op V)).hom a) = 0 := by
    intro a
    exact Stacks.SheafOfModules.biprodSnd_inl F (𝟙_ Z.Modules) (op V) a
  have p4 : ∀ b : Γ((𝟙_ Z.Modules), V), ((biprod.snd : F ⊞ (𝟙_ Z.Modules) ⟶ (𝟙_ Z.Modules)).val.app (op V)).hom
      (((biprod.inr : (𝟙_ Z.Modules) ⟶ F ⊞ (𝟙_ Z.Modules)).val.app (op V)).hom b) = b := by
    intro b
    exact Stacks.SheafOfModules.biprodSnd_inr F (𝟙_ Z.Modules) (op V) b
  let e1 : Γ(G, V) ≃ₗ[Γ(Z, V)] Γ(F ⊞ (𝟙_ Z.Modules), V) := LinearEquiv.ofLinearMap
    ((θ.hom.val.app (op V)).hom) ((θ.inv.val.app (op V)).hom)
    (by
      ext s
      have hcomp := LinearMap.congr_fun (happ_comp θ.inv θ.hom) s
      have hid : (ModuleCat.Hom.hom (((θ.inv ≫ θ.hom).val.app (op V)))) s = s := by
        have h := congrArg (fun f : (F ⊞ (𝟙_ Z.Modules)) ⟶ (F ⊞ (𝟙_ Z.Modules)) =>
          ModuleCat.Hom.hom (f.val.app (op V))) θ.inv_hom_id
        have h2 := LinearMap.congr_fun h s
        exact h2
      exact hcomp.symm.trans hid)
    (by
      ext s
      have hcomp := LinearMap.congr_fun (happ_comp θ.hom θ.inv) s
      have hid : (ModuleCat.Hom.hom (((θ.hom ≫ θ.inv).val.app (op V)))) s = s := by
        have h := congrArg (fun f : G ⟶ G =>
          ModuleCat.Hom.hom (f.val.app (op V))) θ.hom_inv_id
        have h2 := LinearMap.congr_fun h s
        exact h2
      exact hcomp.symm.trans hid)
  let e2 : Γ(F ⊞ (𝟙_ Z.Modules), V) ≃ₗ[Γ(Z, V)] Γ(F, V) × Γ((𝟙_ Z.Modules), V) := LinearEquiv.ofLinearMap
    (LinearMap.prod ((biprod.fst : F ⊞ (𝟙_ Z.Modules) ⟶ F).val.app (op V)).hom
      ((biprod.snd : F ⊞ (𝟙_ Z.Modules) ⟶ (𝟙_ Z.Modules)).val.app (op V)).hom)
    (LinearMap.coprod ((biprod.inl : F ⟶ F ⊞ (𝟙_ Z.Modules)).val.app (op V)).hom
      ((biprod.inr : (𝟙_ Z.Modules) ⟶ F ⊞ (𝟙_ Z.Modules)).val.app (op V)).hom)
    (by
      apply LinearMap.ext
      rintro ⟨a, b⟩
      show (((biprod.fst : F ⊞ (𝟙_ Z.Modules) ⟶ F).val.app (op V)).hom
          (((biprod.inl : F ⟶ F ⊞ (𝟙_ Z.Modules)).val.app (op V)).hom a +
            ((biprod.inr : (𝟙_ Z.Modules) ⟶ F ⊞ (𝟙_ Z.Modules)).val.app (op V)).hom b),
        ((biprod.snd : F ⊞ (𝟙_ Z.Modules) ⟶ (𝟙_ Z.Modules)).val.app (op V)).hom
          (((biprod.inl : F ⟶ F ⊞ (𝟙_ Z.Modules)).val.app (op V)).hom a +
            ((biprod.inr : (𝟙_ Z.Modules) ⟶ F ⊞ (𝟙_ Z.Modules)).val.app (op V)).hom b)) = (a, b)
      rw [map_add, map_add, p1, p2, p3, p4]
      exact Prod.ext (add_zero a) (zero_add b))
    (by
      apply LinearMap.ext
      intro s
      have h := Stacks.SheafOfModules.biprodSections_total F (𝟙_ Z.Modules) (op V) s
      exact h)
  let e3 : Γ((𝟙_ Z.Modules), V) ≃ₗ[Γ(Z, V)] Γ(Z, V) := LinearEquiv.ofLinearMap
    LinearMap.id LinearMap.id (by ext s; rfl) (by ext s; rfl)
  let e : Γ(G, V) ≃ₗ[Γ(Z, V)] Γ(F, V) × Γ(Z, V) :=
    e1.trans (e2.trans (LinearEquiv.prodCongr (LinearEquiv.refl Γ(Z, V) Γ(F, V)) e3))
  have hfst_e : ∀ x : Γ(G, V), (e x).1 = qU x := by
    intro x
    have h2 := LinearMap.congr_fun (happ_comp θ.hom (biprod.fst : F ⊞ (𝟙_ Z.Modules) ⟶ F)) x
    have hsec : (ModuleCat.Hom.hom (((θ.hom ≫ biprod.fst).val.app (op V)))) x =
        (ModuleCat.Hom.hom (q.val.app (op V))) x := by
      have h := congrArg (fun f : G ⟶ F =>
        ModuleCat.Hom.hom (f.val.app (op V))) htan
      exact LinearMap.congr_fun h x
    exact h2.symm.trans hsec
  -- The affine projective-bundle isomorphism induced by `e`.
  have hspan_e : Submodule.span Γ(Z, V) (Set.range e.toLinearMap) = ⊤ := by
    rw [LinearEquiv.coe_toLinearMap, Set.range_eq_univ.mpr e.surjective,
      Submodule.span_univ]
  have hspan_es : Submodule.span Γ(Z, V) (Set.range e.symm.toLinearMap) = ⊤ := by
    rw [LinearEquiv.coe_toLinearMap, Set.range_eq_univ.mpr e.symm.surjective,
      Submodule.span_univ]
  have hspanfst : Submodule.span Γ(Z, V)
      (Set.range (LinearMap.fst Γ(Z, V) Γ(F, V) Γ(Z, V))) = ⊤ := by
    simp [Set.range_eq_univ.mpr LinearMap.fst_surjective]
  have hspan_idF : Submodule.span Γ(Z, V)
      (Set.range (LinearMap.id : Γ(F, V) × Γ(Z, V) →ₗ[Γ(Z, V)]
        Γ(F, V) × Γ(Z, V))) = ⊤ := by
    simp
  have hspan_idG : Submodule.span Γ(Z, V)
      (Set.range (LinearMap.id : Γ(G, V) →ₗ[Γ(Z, V)] Γ(G, V))) = ⊤ := by
    simp
  let Ψhom : affineProjectiveBundle Γ(Z, V) (Γ(F, V) × Γ(Z, V)) ⟶
      affineProjectiveBundle Γ(Z, V) Γ(G, V) :=
    affineProjectiveBundle.map (RingHom.id _) e.toLinearMap hspan_e
  let Ψinv : affineProjectiveBundle Γ(Z, V) Γ(G, V) ⟶
      affineProjectiveBundle Γ(Z, V) (Γ(F, V) × Γ(Z, V)) :=
    affineProjectiveBundle.map (RingHom.id _) e.symm.toLinearMap hspan_es
  have hcomp1 : Ψhom ≫ Ψinv = 𝟙 _ := by
    calc Ψhom ≫ Ψinv
        = affineProjectiveBundle.map (RingHom.id Γ(Z, V)) LinearMap.id
            hspan_idF := by
          rw [affineProjectiveBundle.map_eq_comp (by simp) e.symm.toLinearMap
            e.toLinearMap LinearMap.id (fun x => by simp) hspan_es hspan_e
            hspan_idF]
      _ = 𝟙 _ := affineProjectiveBundle.map_eq_id rfl _ (fun x => rfl) _
  have hcomp2 : Ψinv ≫ Ψhom = 𝟙 _ := by
    calc Ψinv ≫ Ψhom
        = affineProjectiveBundle.map (RingHom.id Γ(Z, V)) LinearMap.id
            hspan_idG := by
          rw [affineProjectiveBundle.map_eq_comp (by simp) e.toLinearMap
            e.symm.toLinearMap LinearMap.id (fun x => by simp) hspan_e hspan_es
            hspan_idG]
      _ = 𝟙 _ := affineProjectiveBundle.map_eq_id rfl _ (fun x => rfl) _
  let Ψ : affineProjectiveBundle Γ(Z, V) (Γ(F, V) × Γ(Z, V)) ≅
      affineProjectiveBundle Γ(Z, V) Γ(G, V) := ⟨Ψhom, Ψinv, hcomp1, hcomp2⟩
  have hΨhom : Ψ.hom = Ψhom := rfl
  have hΨinv : Ψ.inv = Ψinv := rfl
  let chart := affineProjectiveBundle.map (RingHom.id Γ(Z, V)) qU hqU
  have hchart_eq : chart =
      affineProjectiveBundle.map (RingHom.id Γ(Z, V))
          (LinearMap.fst Γ(Z, V) Γ(F, V) Γ(Z, V)) hspanfst ≫ Ψhom :=
    affineProjectiveBundle.map_eq_comp (by simp) e.toLinearMap
      (LinearMap.fst Γ(Z, V) Γ(F, V) Γ(Z, V)) qU
      (fun x => (hfst_e x).symm) hspan_e hspanfst hqU
  -- The chart square at `U` is cartesian.
  have hchartπ : chart ≫ (projectiveBundleGluingData G).natTrans.app U =
      (projectiveBundleGluingData F).natTrans.app U := by
    let i := (affineOpens_isAffineOpen U).isoSpec.inv
    change affineProjectiveBundle.map (RingHom.id Γ(Z, V)) qU hqU ≫
        (affineProjectiveBundle.π Γ(Z, V) Γ(G, V) ≫ i) =
      affineProjectiveBundle.π Γ(Z, V) Γ(F, V) ≫ i
    rw [← Category.assoc, affineProjectiveBundle.map_π]
    simp
  have hπ' : j ≫ (projectiveBundleGluingData G).toBase =
      (projectiveBundleGluingData F).toBase := hπ
  haveI : IsOpenImmersion (colimit.ι (projectiveBundleGluingData G).functor U) :=
    AlgebraicGeometry.Scheme.instIsOpenImmersionF
      (projectiveBundleGluingData G).cover U
  haveI : IsOpenImmersion (colimit.ι (projectiveBundleGluingData F).functor U) :=
    AlgebraicGeometry.Scheme.instIsOpenImmersionF
      (projectiveBundleGluingData F).cover U
  have hsq : IsPullback chart (colimit.ι (projectiveBundleGluingData F).functor U)
      (colimit.ι (projectiveBundleGluingData G).functor U) j := by
    refine IsPullback.of_right ?_ hchartU.symm
      ((projectiveBundleGluingData G).isPullback_natTrans_ι_toBase U)
    rw [hchartπ]
    exact hπ'.symm ▸ (projectiveBundleGluingData F).isPullback_natTrans_ι_toBase U
  -- Lift the point to the chart over `U`.
  have hxU : x ∈ (colimit.ι (projectiveBundleGluingData G).functor U).opensRange := by
    rw [← Stacks.AffineAlgebraEquivalence.toBase_preimage_eq_opensRange (projectiveBundleGluingData G) U]
    exact hzV
  obtain ⟨xU, hxUeq⟩ := hxU
  -- Cover the product projective bundle by product-basis charts.
  let bG := bF.prod (Module.Basis.singleton Unit Γ(Z, V))
  have hf_irr : (HomogeneousIdeal.irrelevant
        (SymmetricAlgebra.grading Γ(Z, V) (Γ(F, V) × Γ(Z, V)))).toIdeal ≤
      Ideal.span (Set.range (fun j => SymmetricAlgebra.ι Γ(Z, V) _ (bG j))) := by
    have h := SymmetricAlgebra.irrelevant_le_span_ι (R := Γ(Z, V))
      (M := Γ(F, V) × Γ(Z, V))
    refine h.trans (Ideal.span_le.mpr ?_)
    rintro _ ⟨m, rfl⟩
    have hm : m ∈ Submodule.span Γ(Z, V) (Set.range bG) := by
      rw [bG.span_eq]
      trivial
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Ideal.subset_span ⟨i, rfl⟩
    | zero =>
      simp
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | smul c x _ hx =>
      rw [map_smul, Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ hx
  let cov := Proj.affineOpenCoverOfIrrelevantLESpan
    (SymmetricAlgebra.grading Γ(Z, V) (Γ(F, V) × Γ(Z, V)))
    (fun j => SymmetricAlgebra.ι Γ(Z, V) _ (bG j))
    (fun j => SymmetricAlgebra.ι_mem_grading_one (bG j)) (fun _ => one_pos) hf_irr
  set xprod : affineProjectiveBundle Γ(Z, V) (Γ(F, V) × Γ(Z, V)) := Ψ.inv xU with hxproddef
  set j0 := cov.idx xprod with hj0def
  obtain ⟨w, hw⟩ := cov.covers xprod
  let W : Scheme.{0} := Spec (cov.X j0)
  let φW : W ⟶ Scheme.Modules.projectiveBundle G :=
    cov.f j0 ≫ Ψ.hom ≫ colimit.ι (projectiveBundleGluingData G).functor U
  -- Identify the pulled-back kernel with the chart kernel.
  have hD : j.ker.comap φW =
      ((affineProjectiveBundle.map (RingHom.id Γ(Z, V))
          (LinearMap.fst Γ(Z, V) Γ(F, V) Γ(Z, V)) hspanfst).ker.comap
        (Proj.awayι (SymmetricAlgebra.grading Γ(Z, V) (Γ(F, V) × Γ(Z, V)))
          (SymmetricAlgebra.ι Γ(Z, V) _ (bG j0))
          (SymmetricAlgebra.ι_mem_grading_one _) one_pos)) := by
    have hkerG : j.ker.comap (colimit.ι (projectiveBundleGluingData G).functor U) =
        chart.ker :=
      (@Stacks.AlgebraicGeometry.Scheme.Hom.ker_eq_comap_ker_of_isPullback _ _ _ _ _ _ _ _ hsq hj).symm
    have hkerΨ : chart.ker.comap Ψ.hom =
        (affineProjectiveBundle.map (RingHom.id Γ(Z, V))
          (LinearMap.fst Γ(Z, V) Γ(F, V) Γ(Z, V)) hspanfst).ker := by
      haveI : IsIso Ψ.hom := ⟨Ψ.inv, Ψ.hom_inv_id, Ψ.inv_hom_id⟩
      have h := Stacks.GenericFlatness.ker_eq_comap_of_isIso_square
        (f := chart)
        (f' := affineProjectiveBundle.map (RingHom.id Γ(Z, V))
          (LinearMap.fst Γ(Z, V) Γ(F, V) Γ(Z, V)) hspanfst)
        (a := 𝟙 (affineProjectiveBundle Γ(Z, V) Γ(F, V)))
        (b := Ψ.hom)
        (by rw [Category.id_comp]; exact hchart_eq.symm)
      exact h.symm
    have hstep1 : j.ker.comap φW = (chart.ker.comap Ψ.hom).comap (cov.f j0) := by
      dsimp only [φW]
      calc (Scheme.Hom.ker j).comap
            (cov.f j0 ≫ Ψ.hom ≫ colimit.ι (projectiveBundleGluingData G).functor U)
          = ((Scheme.Hom.ker j).comap
              (Ψ.hom ≫ colimit.ι (projectiveBundleGluingData G).functor U)).comap
              (cov.f j0) :=
            Scheme.IdealSheafData.comap_comp (Scheme.Hom.ker j)
              (cov.f j0)
              (Ψ.hom ≫ colimit.ι (projectiveBundleGluingData G).functor U)
        _ = (((Scheme.Hom.ker j).comap
              (colimit.ι (projectiveBundleGluingData G).functor U)).comap Ψ.hom).comap
              (cov.f j0) := by
            rw [Scheme.IdealSheafData.comap_comp (Scheme.Hom.ker j)
              (Ψ.hom) (colimit.ι (projectiveBundleGluingData G).functor U)]
            rfl
        _ = (chart.ker.comap Ψ.hom).comap (cov.f j0) := by
            rw [hkerG]
            rfl
    rw [hstep1, hkerΨ]
    rfl
  refine ⟨W, φW, ?_, ⟨w, ?_⟩, ?_⟩
  · have hcov : IsOpenImmersion (cov.f j0) := by
      show IsOpenImmersion (Proj.awayι _ _ _ _)
      infer_instance
    have hΨiso : IsIso Ψ.hom := ⟨Ψ.inv, Ψ.hom_inv_id, Ψ.inv_hom_id⟩
    have hΨopen : IsOpenImmersion Ψ.hom := IsOpenImmersion.of_isIso Ψ.hom
    have hιopen : IsOpenImmersion
        (colimit.ι (projectiveBundleGluingData G).functor U) :=
      AlgebraicGeometry.Scheme.instIsOpenImmersionF
        (projectiveBundleGluingData G).cover U
    have hcompopen : IsOpenImmersion
        (Ψ.hom ≫ colimit.ι (projectiveBundleGluingData G).functor U) :=
      @IsOpenImmersion.comp _ _ _ Ψ.hom
        (colimit.ι (projectiveBundleGluingData G).functor U) hΨopen hιopen
    exact @IsOpenImmersion.comp _ _ _ (cov.f j0)
      (Ψ.hom ≫ colimit.ι (projectiveBundleGluingData G).functor U) hcov hcompopen
  · show (Ψ.hom ≫ colimit.ι (projectiveBundleGluingData G).functor U) (cov.f j0 w) = x
    rw [hw, hxproddef]
    change (colimit.ι (projectiveBundleGluingData G).functor U) (Ψ.hom (Ψ.inv xU)) = x
    have hpt : Ψ.hom (Ψ.inv xU) = xU := by
      have h := congrArg (fun f : affineProjectiveBundle Γ(Z, V) Γ(G, V) ⟶
          affineProjectiveBundle Γ(Z, V) Γ(G, V) => f xU) Ψ.inv_hom_id
      exact h
    rw [hpt, hxUeq]
  · rw [hD]
    apply hconv
    exact (HodgeAtoms.deformation_exceptional_bundle_boundary_map_cartier_chart
      bF j0 hspanfst).1


