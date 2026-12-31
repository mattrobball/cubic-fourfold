module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.graded_frame_sheaf.unit_inclusion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.graded_frame_sheaf.degree_map
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.graded_frame_sheaf.frame_section
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Sites.Abelian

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

/-- Under the rank-one fiber hypothesis, given a compatible sheaf isomorphism, there exists a compatible sheaf isomorphism whose inverse sends the graded section of the chosen local frame to the pair consisting of the zero unit section and the constant integer one section. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.local_normal_form.child2"]
theorem localNormalForm_normalization :
    (h_rank_one : ∀ x : Y, Module.finrank ℂ (E x) = 1) →
    ∀ (U : Opens Y) (s : LocalFrame d Y E U),
      let unitOnU := U.sheafRestrict.obj ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y))
      let integerOnU := U.sheafRestrict.obj
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).obj
          (AddCommGrpCat.of (ULift.{0} ℤ)))
      let frameOnU := U.sheafRestrict.obj (gradedFrameSheaf d Y E)
      ∀ (e : unitOnU ⨯ integerOnU ≅ frameOnU),
        (Limits.prod.lift (𝟙 unitOnU) (0 : unitOnU ⟶ integerOnU)) ≫ e.hom =
          U.sheafRestrict.map (gradedFrameUnitInclusion d Y E) →
        e.hom ≫ U.sheafRestrict.map (gradedFrameDegreeMap d Y E) = Limits.prod.snd →
        ∃ e' : unitOnU ⨯ integerOnU ≅ frameOnU,
          (Limits.prod.lift (𝟙 unitOnU) (0 : unitOnU ⟶ integerOnU)) ≫ e'.hom =
            U.sheafRestrict.map (gradedFrameUnitInclusion d Y E) ∧
          e'.hom ≫ U.sheafRestrict.map (gradedFrameDegreeMap d Y E) = Limits.prod.snd ∧
          (let W : Opens Y := ((show Opens (TopCat.of Y) from U).isOpenEmbedding : Topology.IsOpenEmbedding (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩).hom).isOpenMap.functor.obj (⊤ : Opens U)
           ∃ (h : W ≤ U) (t : LocalFrame d Y E W),
             (∀ z : W, t.toSection z = s.toSection ⟨z, h z.2⟩) ∧
             (Limits.prod.fst : unitOnU ⨯ integerOnU ⟶ unitOnU).hom.app (op ⊤)
               (e'.inv.hom.app (op ⊤) (gradedFrameSection d Y E W t)) = 0 ∧
             (Limits.prod.snd : unitOnU ⨯ integerOnU ⟶ integerOnU).hom.app (op ⊤)
               (e'.inv.hom.app (op ⊤) (gradedFrameSection d Y E W t)) =
               ((constantSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).obj
                 (AddCommGrpCat.of (ULift.{0} ℤ))).obj.map (Limits.terminal.from W).op
                   (((constantSheafAdj (Opens.grothendieckTopology (TopCat.of Y))
                     AddCommGrpCat Limits.terminalIsTerminal).unit.app
                       (AddCommGrpCat.of (ULift.{0} ℤ))) (ULift.up 1))) := by
  intro h_rank_one U s unitOnU integerOnU frameOnU e h_unit h_deg
  let W : Opens Y :=
    ((show Opens (TopCat.of Y) from U).isOpenEmbedding :
      Topology.IsOpenEmbedding (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩).hom).isOpenMap.functor.obj (⊤ : Opens U)
  have h_le : W ≤ U := by
    rintro x ⟨⟨y, hy⟩, -, rfl⟩
    exact hy
  let t : LocalFrame d Y E W :=
    LocalFrame.mk (fun z => s.toSection ⟨z.1, h_le z.2⟩) (by
      let _ : ∀ x, AddCommGroup (E x) := fun _ => Module.addCommMonoidToAddCommGroup ℂ
      exact (s.isLocalFrameOn.mono h_le).congr fun _ x hx => by
        have hxW : x ∈ W := hx
        have hxU : x ∈ U := h_le hxW
        simp only [hxW, hxU, ↓reduceDIte])
  have ht : ∀ z : W, t.toSection z = s.toSection ⟨z, h_le z.2⟩ := fun _ => rfl
  let c₁ : integerOnU.obj.obj (op ⊤) :=
    ((constantSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).obj
      (AddCommGrpCat.of (ULift.{0} ℤ))).obj.map (Limits.terminal.from W).op
        (((constantSheafAdj (Opens.grothendieckTopology (TopCat.of Y))
          AddCommGrpCat Limits.terminalIsTerminal).unit.app
            (AddCommGrpCat.of (ULift.{0} ℤ))) (ULift.up 1))
  let x₀ : frameOnU.obj.obj (op ⊤) := gradedFrameSection d Y E W t
  let u₀ : unitOnU.obj.obj (op ⊤) :=
    (Limits.prod.fst : unitOnU ⨯ integerOnU ⟶ unitOnU).hom.app (op ⊤) (e.inv.hom.app (op ⊤) x₀)
  have h_deg_x₀ :
      (Limits.prod.snd : unitOnU ⨯ integerOnU ⟶ integerOnU).hom.app (op ⊤) (e.inv.hom.app (op ⊤) x₀) = c₁ := by
    have h_inv_snd : e.inv ≫ Limits.prod.snd = U.sheafRestrict.map (gradedFrameDegreeMap d Y E) := by
      rw [← h_deg, Iso.inv_hom_id_assoc]
    have h_app1 : (Limits.prod.snd : unitOnU ⨯ integerOnU ⟶ integerOnU).hom.app (op ⊤)
        (e.inv.hom.app (op ⊤) x₀) =
        (gradedFrameDegreeMap d Y E).hom.app (op W) (gradedFrameSection d Y E W t) := by
      exact congrArg (fun f : frameOnU ⟶ integerOnU => f.hom.app (op ⊤) x₀) h_inv_snd
    rw [h_app1]
    let J := Opens.grothendieckTopology (TopCat.of Y)
    let A := AddCommGrpCat.of (ULift.{0} ℤ)
    let ε : framePresentationPresheaf d Y E ⟶ (Functor.const (Opens Y)ᵒᵖ).obj A := {
      app := fun V => AddCommGrpCat.ofHom ((Proposed.framePresentationData d Y E).2.2.1 V.unop)
      naturality := by
        intro V₁ V₂ f
        ext z
        exact Proposed.framePresentationDegreeNaturality d Y E f z }
    have h_nat_sheaf : (((presheafToSheaf J AddCommGrpCat).map ε).hom.app (op W))
        ((toSheafify J (framePresentationPresheaf d Y E)).app (op W)
          ((Proposed.framePresentationData d Y E).2.2.2 W t)) =
        (toSheafify J ((Functor.const (Opens Y)ᵒᵖ).obj A)).app (op W)
          ((ε.app (op W)) ((Proposed.framePresentationData d Y E).2.2.2 W t)) := by
      have h := congrArg (fun η => η.app (op W) ((Proposed.framePresentationData d Y E).2.2.2 W t))
        (toSheafify_naturality J ε)
      exact h.symm
    have h_deg_val : (ε.app (op W)) ((Proposed.framePresentationData d Y E).2.2.2 W t) = ULift.up 1 := by
      rfl
    have h_lhs : (gradedFrameDegreeMap d Y E).hom.app (op W) (gradedFrameSection d Y E W t) =
        (toSheafify J ((Functor.const (Opens Y)ᵒᵖ).obj A)).app (op W) (ULift.up 1) := by
      change (((presheafToSheaf J AddCommGrpCat).map ε).hom.app (op W))
        ((toSheafify J (framePresentationPresheaf d Y E)).app (op W)
          ((Proposed.framePresentationData d Y E).2.2.2 W t)) = _
      rw [h_nat_sheaf, h_deg_val]
    rw [h_lhs]
    have h_unit_const :
        (constantSheafAdj J AddCommGrpCat Limits.terminalIsTerminal).unit.app A =
          (toSheafify J ((Functor.const (Opens Y)ᵒᵖ).obj A)).app (op (⊤_ (Opens Y))) := by
      simp [constantSheafAdj, Adjunction.comp_unit, constantPresheafAdj_unit_app,
        sheafificationAdjunction_unit_app]
    have h_nat_const := congrArg (fun g => g (ULift.up 1))
      ((toSheafify J ((Functor.const (Opens Y)ᵒᵖ).obj A)).naturality (Limits.terminal.from W).op)
    change (toSheafify J ((Functor.const (Opens Y)ᵒᵖ).obj A)).app (op W) (ULift.up 1) =
      ((constantSheaf J AddCommGrpCat).obj A).obj.map (Limits.terminal.from W).op
        (((constantSheafAdj J AddCommGrpCat Limits.terminalIsTerminal).unit.app A) (ULift.up 1))
    rw [h_unit_const]
    exact h_nat_const
  have h_phi : ∃ φ : integerOnU ⟶ unitOnU, φ.hom.app (op ⊤) c₁ = u₀ := by
    let A := AddCommGrpCat.of (ULift.{0} ℤ)
    let j : TopCat.of U ⟶ TopCat.of Y := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
    have : (Opens.map j).IsContinuous (Opens.grothendieckTopology (TopCat.of Y))
        (Opens.grothendieckTopology (TopCat.of U)) :=
      instIsContinuousOpensCarrierMapGrothendieckTopology j
    let pushU : Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat :=
      ((Opens.map j).sheafPushforwardContinuous AddCommGrpCat
        (Opens.grothendieckTopology (TopCat.of Y))
        (Opens.grothendieckTopology (TopCat.of U))).obj unitOnU
    let f₀ : A ⟶ pushU.obj.obj (op (⊤_ (Opens Y))) :=
      AddCommGrpCat.ofHom
        { toFun := fun n => n.down • (unitOnU.obj.map (homOfLE (le_top : (Opens.map j).obj (⊤_ (Opens Y)) ≤ ⊤)).op u₀)
          map_zero' := zero_zsmul _
          map_add' := fun a b => add_zsmul _ a.down b.down }
    let adj := constantSheafAdj (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat Limits.terminalIsTerminal
    let ψ : (constantSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).obj A ⟶ pushU :=
      (adj.homEquiv A pushU).symm f₀
    let ε : U.sheafRestrict.obj pushU ⟶ unitOnU :=
      ⟨{ app := fun V =>
            unitOnU.obj.map (homOfLE (fun x hx => ⟨x, hx, rfl⟩ :
              V.unop ≤ (Opens.map j).obj
                (((show Opens (TopCat.of Y) from U).isOpenEmbedding :
                  Topology.IsOpenEmbedding (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩).hom).isOpenMap.functor.obj V.unop))).op
         naturality := by
           intro V₁ V₂ f
           change unitOnU.obj.map _ ≫ unitOnU.obj.map _ = unitOnU.obj.map _ ≫ unitOnU.obj.map f
           rw [← Functor.map_comp, ← Functor.map_comp]
           congr 1 }⟩
    refine ⟨U.sheafRestrict.map ψ ≫ ε, ?_⟩
    have h_adj : ψ.hom.app (op (⊤_ (Opens Y))) (adj.unit.app A (ULift.up 1)) = f₀ (ULift.up 1) := by
      have h_eq : adj.homEquiv A pushU ψ = f₀ := (adj.homEquiv A pushU).apply_symm_apply f₀
      rw [Adjunction.homEquiv_unit] at h_eq
      exact congrArg (fun g => g (ULift.up 1)) h_eq
    have h_nat_ψ := congrArg (fun g => g (adj.unit.app A (ULift.up 1)))
      (ψ.hom.naturality (Limits.terminal.from W).op)
    change ε.hom.app (op ⊤) ((U.sheafRestrict.map ψ).hom.app (op ⊤) c₁) = u₀
    have h_res_ψ : (U.sheafRestrict.map ψ).hom.app (op ⊤) c₁ =
        pushU.obj.map (Limits.terminal.from W).op (ψ.hom.app (op (⊤_ (Opens Y))) (adj.unit.app A (ULift.up 1))) :=
      h_nat_ψ
    rw [h_res_ψ, h_adj]
    have hf₀ : f₀ (ULift.up 1) =
        unitOnU.obj.map (homOfLE (le_top : (Opens.map j).obj (⊤_ (Opens Y)) ≤ ⊤)).op u₀ :=
      one_zsmul _
    rw [hf₀]
    have h_comp :
        unitOnU.obj.map (homOfLE (le_top : (Opens.map j).obj (⊤_ (Opens Y)) ≤ ⊤)).op ≫
        pushU.obj.map (Limits.terminal.from W).op ≫
        ε.hom.app (op ⊤) = 𝟙 (unitOnU.obj.obj (op ⊤)) := by
      let m₁ : op (⊤ : Opens U) ⟶ op ((Opens.map j).obj (⊤_ (Opens Y))) :=
        (homOfLE (le_top : (Opens.map j).obj (⊤_ (Opens Y)) ≤ ⊤)).op
      let m₂ : op ((Opens.map j).obj (⊤_ (Opens Y))) ⟶ op ((Opens.map j).obj W) :=
        ((Opens.map j).map (Limits.terminal.from W)).op
      let m₃ : op ((Opens.map j).obj W) ⟶ op (⊤ : Opens U) :=
        (homOfLE (fun x hx => ⟨x, hx, rfl⟩ : (⊤ : Opens U) ≤ (Opens.map j).obj W)).op
      change unitOnU.obj.map m₁ ≫ unitOnU.obj.map m₂ ≫ unitOnU.obj.map m₃ = 𝟙 (unitOnU.obj.obj (op ⊤))
      rw [← Functor.map_comp, ← Functor.map_comp, Subsingleton.elim (m₁ ≫ m₂ ≫ m₃) (𝟙 _), CategoryTheory.Functor.map_id]
    exact congrArg (fun g => g u₀) h_comp
  rcases h_phi with ⟨φ, hφ⟩
  let α_hom : unitOnU ⨯ integerOnU ⟶ unitOnU ⨯ integerOnU :=
    Limits.prod.lift (Limits.prod.fst + Limits.prod.snd ≫ φ) Limits.prod.snd
  let α_inv : unitOnU ⨯ integerOnU ⟶ unitOnU ⨯ integerOnU :=
    Limits.prod.lift (Limits.prod.fst - Limits.prod.snd ≫ φ) Limits.prod.snd
  have hα_hi : α_hom ≫ α_inv = 𝟙 _ := by
    ext <;> simp [α_hom, α_inv]
  have hα_ih : α_inv ≫ α_hom = 𝟙 _ := by
    ext <;> simp [α_hom, α_inv]
  let α : unitOnU ⨯ integerOnU ≅ unitOnU ⨯ integerOnU := ⟨α_hom, α_inv, hα_hi, hα_ih⟩
  refine ⟨α ≪≫ e, ?_, ?_, h_le, t, ht, ?_, ?_⟩
  · have h_lift : Limits.prod.lift (𝟙 unitOnU) (0 : unitOnU ⟶ integerOnU) ≫ α.hom =
        Limits.prod.lift (𝟙 unitOnU) (0 : unitOnU ⟶ integerOnU) := by
      ext <;> simp [α, α_hom]
    rw [Iso.trans_hom, ← Category.assoc, h_lift, h_unit]
  · rw [Iso.trans_hom, Category.assoc, h_deg]
    simp [α, α_hom]
  · have h_fst : (α ≪≫ e).inv ≫ Limits.prod.fst =
        e.inv ≫ Limits.prod.fst - e.inv ≫ Limits.prod.snd ≫ φ := by
      simp [α, α_inv]
    have h_app := congrArg (fun f : frameOnU ⟶ unitOnU => f.hom.app (op ⊤) x₀) h_fst
    change (Limits.prod.fst : unitOnU ⨯ integerOnU ⟶ unitOnU).hom.app (op ⊤)
        ((α ≪≫ e).inv.hom.app (op ⊤) x₀) = 0
    have h_sub : ((α ≪≫ e).inv ≫ Limits.prod.fst).hom.app (op ⊤) x₀ =
        (Limits.prod.fst : unitOnU ⨯ integerOnU ⟶ unitOnU).hom.app (op ⊤)
          ((α ≪≫ e).inv.hom.app (op ⊤) x₀) := rfl
    rw [← h_sub, h_app]
    change u₀ - φ.hom.app (op ⊤)
      ((Limits.prod.snd : unitOnU ⨯ integerOnU ⟶ integerOnU).hom.app (op ⊤)
        (e.inv.hom.app (op ⊤) x₀)) = 0
    rw [h_deg_x₀, hφ, sub_self]
  · have h_snd : (α ≪≫ e).inv ≫ Limits.prod.snd = e.inv ≫ Limits.prod.snd := by
      simp [α, α_inv]
    have h_app := congrArg (fun f : frameOnU ⟶ integerOnU => f.hom.app (op ⊤) x₀) h_snd
    exact h_app.trans h_deg_x₀

end HodgeAtoms

end
