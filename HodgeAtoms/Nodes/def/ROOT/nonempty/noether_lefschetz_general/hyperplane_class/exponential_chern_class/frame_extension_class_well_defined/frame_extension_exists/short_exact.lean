module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Topology.Sheaves.LocallySurjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.graded_frame_sheaf.short_complex
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.local_normal_form
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.local_frame.bridge
import Mathlib.Topology.Sheaves.Abelian

@[expose] public section

open CategoryTheory TopologicalSpace Opposite Bundle
open TopologicalSpace.Opens
open scoped ContDiff Manifold

namespace HodgeAtoms

variable (d : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y]
variable (E : Y → Type) [∀ x, AddCommMonoid (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E]
  [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ, Fin d → ℂ)]

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.short_exact"]
theorem gradedFrameShortExact : (gradedFrameShortComplex d Y E).ShortExact := by
  have h_rank_one : ∀ y : Y, Module.finrank ℂ (E y) = 1 := by
    intro y
    let triv := trivializationAt ℂ E y
    have hy : y ∈ triv.baseSet := mem_baseSet_trivializationAt ℂ E y
    have hfin := (triv.continuousLinearEquivAt ℂ y hy).toLinearEquiv.finrank_eq
    simpa [Module.finrank_self] using hfin
  have h_local_frame : ∀ x : Y, ∃ (U : Opens Y) (_ : x ∈ U), Nonempty (LocalFrame d Y E U) := by
    intro x
    let triv := trivializationAt ℂ E x
    let U : Opens Y := ⟨triv.baseSet, triv.open_baseSet⟩
    have hxU : x ∈ U := mem_baseSet_trivializationAt ℂ E x
    refine ⟨U, hxU, ⟨LocalFrame.mk (fun y => triv.symm y.1 (1 : ℂ)) (
      LocalFrame.isLocalFrameOn_of_ne_zero_contMDiff (d := d) (fun y => triv.symm y.1 (1 : ℂ)) ?_ ?_)⟩⟩
    · intro y hy0
      have h1 : (triv.continuousLinearEquivAt ℂ y.1 y.2) (triv.symm y.1 (1 : ℂ)) = (1 : ℂ) := by
        rw [triv.continuousLinearEquivAt_apply ℂ]
        exact congrArg Prod.snd (triv.apply_mk_symm y.2 (1 : ℂ))
      rw [hy0, map_zero] at h1
      exact zero_ne_one h1
    · have hpair : ContMDiff 𝓘(ℂ, Fin d → ℂ) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) ω
          (fun y : U => (y.1, (1 : ℂ))) :=
        contMDiff_subtypeVal.prodMk contMDiff_const
      have hcomp : ContMDiff 𝓘(ℂ, Fin d → ℂ) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) ω
          (fun y : U => triv.toOpenPartialHomeomorph.symm (y.1, (1 : ℂ))) :=
        triv.contMDiffOn_symm.comp_contMDiff hpair (fun y => by
          rw [triv.target_eq]
          exact ⟨y.2, Set.mem_univ _⟩)
      refine hcomp.congr fun y => ?_
      exact triv.mk_symm y.2 (1 : ℂ)
  have h_local_split : ∀ x : Y,
      ∃ (U : Opens Y) (_ : x ∈ U),
        let unitOnU := U.sheafRestrict.obj ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y))
        let integerOnU := U.sheafRestrict.obj
          ((constantSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).obj
            (AddCommGrpCat.of (ULift.{0} ℤ)))
        let frameOnU := U.sheafRestrict.obj (gradedFrameSheaf d Y E)
        ∃ (r : frameOnU ⟶ unitOnU) (sec : integerOnU ⟶ frameOnU),
          U.sheafRestrict.map (gradedFrameUnitInclusion d Y E) ≫ r = 𝟙 unitOnU ∧
          sec ≫ U.sheafRestrict.map (gradedFrameDegreeMap d Y E) = 𝟙 integerOnU ∧
          r ≫ U.sheafRestrict.map (gradedFrameUnitInclusion d Y E) +
            U.sheafRestrict.map (gradedFrameDegreeMap d Y E) ≫ sec = 𝟙 frameOnU := by
    intro x
    obtain ⟨U, hxU, ⟨s⟩⟩ := h_local_frame x
    dsimp only
    let unitOnU := U.sheafRestrict.obj ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y))
    let integerOnU := U.sheafRestrict.obj
      ((constantSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).obj
        (AddCommGrpCat.of (ULift.{0} ℤ)))
    let frameOnU := U.sheafRestrict.obj (gradedFrameSheaf d Y E)
    obtain ⟨e, he_unit, he_deg, -, -⟩ := gradedFrameSheaf_local_normal_form d Y E h_rank_one U s
    have hsum :
        (Limits.prod.fst : unitOnU ⨯ integerOnU ⟶ unitOnU) ≫
            Limits.prod.lift (𝟙 unitOnU) (0 : unitOnU ⟶ integerOnU) +
          (Limits.prod.snd : unitOnU ⨯ integerOnU ⟶ integerOnU) ≫
            Limits.prod.lift (0 : integerOnU ⟶ unitOnU) (𝟙 integerOnU) =
          𝟙 (unitOnU ⨯ integerOnU) := by
      apply Limits.prod.hom_ext
      · simp
      · simp
    refine ⟨U, hxU, e.inv ≫ Limits.prod.fst,
      Limits.prod.lift (0 : integerOnU ⟶ unitOnU) (𝟙 integerOnU) ≫ e.hom, ?_, ?_, ?_⟩
    · rw [← he_unit, Category.assoc, e.hom_inv_id_assoc]
      simp
    · rw [Category.assoc, he_deg]
      exact Limits.prod.lift_snd _ _
    · have hg : e.inv ≫ Limits.prod.snd = U.sheafRestrict.map (gradedFrameDegreeMap d Y E) := by
        rw [← he_deg, e.inv_hom_id_assoc]
      calc
        (e.inv ≫ Limits.prod.fst) ≫ U.sheafRestrict.map (gradedFrameUnitInclusion d Y E) +
            U.sheafRestrict.map (gradedFrameDegreeMap d Y E) ≫
              (Limits.prod.lift (0 : integerOnU ⟶ unitOnU) (𝟙 integerOnU) ≫ e.hom)
          = (e.inv ≫ Limits.prod.fst) ≫
              (Limits.prod.lift (𝟙 unitOnU) (0 : unitOnU ⟶ integerOnU) ≫ e.hom) +
            (e.inv ≫ Limits.prod.snd) ≫
              (Limits.prod.lift (0 : integerOnU ⟶ unitOnU) (𝟙 integerOnU) ≫ e.hom) := by
              rw [he_unit, hg]
        _ = e.inv ≫
              ((Limits.prod.fst : unitOnU ⨯ integerOnU ⟶ unitOnU) ≫
                  Limits.prod.lift (𝟙 unitOnU) (0 : unitOnU ⟶ integerOnU) +
                (Limits.prod.snd : unitOnU ⨯ integerOnU ⟶ integerOnU) ≫
                  Limits.prod.lift (0 : integerOnU ⟶ unitOnU) (𝟙 integerOnU)) ≫ e.hom := by
              rw [Preadditive.add_comp, Preadditive.comp_add]
              simp only [Category.assoc]
              rfl
        _ = 𝟙 frameOnU := by
              rw [hsum, Category.id_comp, e.inv_hom_id]
  let S := gradedFrameShortComplex d Y E
  refine ShortComplex.ShortExact.mk' ?exact ?mono ?epi
  · rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
    intro x
    rw [ShortComplex.ab_exact_iff]
    intro c hc
    obtain ⟨U, hxU, r, sec, -, -, hsplit⟩ := h_local_split x
    obtain ⟨V, hxV, y, rfl⟩ := TopCat.Presheaf.exists_germ_eq S.X₂.obj c
    have hc' : TopCat.Presheaf.germ S.X₃.obj V x hxV (S.g.hom.app (op V) y) =
        TopCat.Presheaf.germ S.X₃.obj V x hxV 0 := by
      have h0 : TopCat.Presheaf.germ S.X₃.obj V x hxV 0 = 0 := map_zero _
      rw [h0, ← TopCat.Presheaf.stalkFunctor_map_germ_apply V x hxV S.g.hom y]
      exact hc
    obtain ⟨V₁, hxV₁, i₁, i₂, hV₁⟩ := TopCat.Presheaf.germ_eq S.X₃.obj x hxV hxV _ _ hc'
    have hV₁0 : S.X₃.obj.map i₁.op (S.g.hom.app (op V) y) = 0 := by
      simpa using hV₁
    let ι := (show Opens (TopCat.of Y) from U).isOpenEmbedding.isOpenMap.functor
    let W' : Opens (TopCat.of U) := ⟨Subtype.val ⁻¹' (V₁ : Set Y), V₁.isOpen.preimage continuous_subtypeVal⟩
    let W : Opens Y := ι.obj W'
    have hWV₁ : W ≤ V₁ := by
      rintro z ⟨⟨w, _⟩, hw, rfl⟩
      exact hw
    have hxW : x ∈ W := ⟨⟨x, hxU⟩, hxV₁, rfl⟩
    have hWV : W ≤ V := le_trans hWV₁ (leOfHom i₁)
    let yW : S.X₂.obj.obj (op W) := S.X₂.obj.map (homOfLE hWV).op y
    have hgyW : S.g.hom.app (op W) yW = 0 := by
      have hnat : S.g.hom.app (op W) yW = S.X₃.obj.map (homOfLE hWV).op (S.g.hom.app (op V) y) := by
        simp [yW]
      have hfac : (homOfLE hWV).op = i₁.op ≫ (homOfLE hWV₁).op := Subsingleton.elim _ _
      calc
        S.g.hom.app (op W) yW
            = S.X₃.obj.map (homOfLE hWV).op (S.g.hom.app (op V) y) := hnat
        _ = S.X₃.obj.map (homOfLE hWV₁).op (S.X₃.obj.map i₁.op (S.g.hom.app (op V) y)) := by
              rw [hfac, Functor.map_comp]
              rfl
        _ = 0 := by
              rw [hV₁0, map_zero]
    let uW : S.X₁.obj.obj (op W) := r.hom.app (op W') yW
    let t1 : S.X₂.obj.obj (op W) := S.f.hom.app (op W) uW
    let t2 : S.X₂.obj.obj (op W) := sec.hom.app (op W') (S.g.hom.app (op W) yW)
    have hsplitW : t1 + t2 = yW := congrArg (fun φ => φ.hom.app (op W') yW) hsplit
    have ht2 : t2 = 0 :=
      (congrArg (sec.hom.app (op W')).hom hgyW).trans (map_zero (sec.hom.app (op W')).hom)
    rw [ht2, add_zero] at hsplitW
    refine ⟨TopCat.Presheaf.germ S.X₁.obj W x hxW uW, ?_⟩
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map S.f.hom
      (TopCat.Presheaf.germ S.X₁.obj W x hxW uW) =
      TopCat.Presheaf.germ S.X₂.obj V x hxV y
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, show S.f.hom.app (op W) uW = yW from hsplitW]
    exact TopCat.Presheaf.germ_res_apply S.X₂.obj (homOfLE hWV) x hxW y
  · rw [TopCat.Presheaf.mono_iff_stalk_mono]
    intro x
    rw [AddCommGrpCat.mono_iff_injective]
    intro a₁ a₂ ha
    apply sub_eq_zero.mp
    set a := a₁ - a₂
    have ha0 : ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map S.f.hom) a = 0 := by
      change ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map S.f.hom) (a₁ - a₂) = 0
      rw [map_sub, ha, sub_self]
    obtain ⟨U, hxU, r, -, hr, -, -⟩ := h_local_split x
    obtain ⟨V, hxV, u, hu⟩ := TopCat.Presheaf.exists_germ_eq S.X₁.obj a
    rw [← hu] at ha0 ⊢
    have ha' : TopCat.Presheaf.germ S.X₂.obj V x hxV (S.f.hom.app (op V) u) =
        TopCat.Presheaf.germ S.X₂.obj V x hxV 0 := by
      have h0 : TopCat.Presheaf.germ S.X₂.obj V x hxV 0 = 0 := map_zero _
      rw [h0, ← TopCat.Presheaf.stalkFunctor_map_germ_apply V x hxV S.f.hom u]
      exact ha0
    obtain ⟨V₁, hxV₁, i₁, i₂, hV₁⟩ := TopCat.Presheaf.germ_eq S.X₂.obj x hxV hxV _ _ ha'
    have hV₁0 : S.X₂.obj.map i₁.op (S.f.hom.app (op V) u) = 0 := by
      simpa using hV₁
    let ι := (show Opens (TopCat.of Y) from U).isOpenEmbedding.isOpenMap.functor
    let W' : Opens (TopCat.of U) := ⟨Subtype.val ⁻¹' (V₁ : Set Y), V₁.isOpen.preimage continuous_subtypeVal⟩
    let W : Opens Y := ι.obj W'
    have hWV₁ : W ≤ V₁ := by
      rintro z ⟨⟨w, _⟩, hw, rfl⟩
      exact hw
    have hxW : x ∈ W := ⟨⟨x, hxU⟩, hxV₁, rfl⟩
    have hWV : W ≤ V := le_trans hWV₁ (leOfHom i₁)
    let uW : S.X₁.obj.obj (op W) := S.X₁.obj.map (homOfLE hWV).op u
    have hfuW : S.f.hom.app (op W) uW = 0 := by
      have hnat : S.f.hom.app (op W) uW = S.X₂.obj.map (homOfLE hWV).op (S.f.hom.app (op V) u) := by
        simp [uW]
      have hfac : (homOfLE hWV).op = i₁.op ≫ (homOfLE hWV₁).op := Subsingleton.elim _ _
      calc
        S.f.hom.app (op W) uW
            = S.X₂.obj.map (homOfLE hWV).op (S.f.hom.app (op V) u) := hnat
        _ = S.X₂.obj.map (homOfLE hWV₁).op (S.X₂.obj.map i₁.op (S.f.hom.app (op V) u)) := by
              rw [hfac, Functor.map_comp]
              rfl
        _ = 0 := by
              rw [hV₁0, map_zero]
    have huW0 : uW = 0 := by
      have h : (r.hom.app (op W')).hom (S.f.hom.app (op W) uW) = uW :=
        congrArg (fun φ => φ.hom.app (op W') uW) hr
      exact h.symm.trans
        ((congrArg (r.hom.app (op W')).hom hfuW).trans (map_zero (r.hom.app (op W')).hom))
    rw [← TopCat.Presheaf.germ_res_apply S.X₁.obj (homOfLE hWV) x hxW u]
    change TopCat.Presheaf.germ S.X₁.obj W x hxW uW = 0
    rw [huW0, map_zero]
  · refine (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp ?_
    refine (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).2 ?_
    intro x b
    obtain ⟨U, hxU, -, sec, -, hsec, -⟩ := h_local_split x
    obtain ⟨V, hxV, z, rfl⟩ := TopCat.Presheaf.exists_germ_eq S.X₃.obj b
    let ι := (show Opens (TopCat.of Y) from U).isOpenEmbedding.isOpenMap.functor
    let W' : Opens (TopCat.of U) := ⟨Subtype.val ⁻¹' (V : Set Y), V.isOpen.preimage continuous_subtypeVal⟩
    let W : Opens Y := ι.obj W'
    have hWV : W ≤ V := by
      rintro w ⟨⟨v, _⟩, hv, rfl⟩
      exact hv
    have hxW : x ∈ W := ⟨⟨x, hxU⟩, hxV, rfl⟩
    let zW : S.X₃.obj.obj (op W) := S.X₃.obj.map (homOfLE hWV).op z
    let yW : S.X₂.obj.obj (op W) := sec.hom.app (op W') zW
    have hgyW : S.g.hom.app (op W) yW = zW :=
      congrArg (fun φ => φ.hom.app (op W') zW) hsec
    refine ⟨TopCat.Presheaf.germ S.X₂.obj W x hxW yW, ?_⟩
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, hgyW]
    exact TopCat.Presheaf.germ_res_apply S.X₃.obj (homOfLE hWV) x hxW z

end HodgeAtoms

end
