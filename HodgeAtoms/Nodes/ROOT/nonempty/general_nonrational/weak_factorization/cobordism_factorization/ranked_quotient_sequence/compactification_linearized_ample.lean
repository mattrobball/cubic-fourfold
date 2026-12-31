module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.relProjDegreeOneQuotient
public import HodgeAtoms.Nodes.Concepts.CompactifiedCobordism
public import HodgeAtoms.Nodes.«def».concept.relatively_ample_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.sym2_linearization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import Oka.AlgebraicGeometry.Modules.Coherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_equivariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_over_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.projective_bundle_action_commutation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.symmetric_power_is_coherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.veronese_embedding_ample
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.projective_bundle_restriction_linearization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal.locally_noetherian_qc_module_iff_coherent.qc_finite_type_is_coherent_module

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles HodgeAtoms.Stack
  _root_.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

local notation "𝐒[" K "]" => Spec (CommRingCat.of K)
local notation "𝐆[" K "]" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- The data of `exists_linearized_relativelyAmple_of_compactifiedCobordism`, with the quotient
map `s` identified with the one obtained from the universal quotient. -/
theorem exists_canonical_linearized_relativelyAmple_of_compactifiedCobordism
    {K : Type} [Field K] [IsAlgClosed K]
    {V : Scheme.{0}} (v : V ⟶ 𝐒[K])
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆[K] (Over.mk v)]
    {X₁ X₂ : Scheme.{0}} (x₁ : X₁ ⟶ 𝐒[K]) (x₂ : X₂ ⟶ 𝐒[K])
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (D : CompactifiedCobordism v normal x₁ x₂ φ hφ B) :
    letI := D.actionVbar
    letI := D.actionX₂
    have : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian x₂
    have : SheafOfModules.IsCoherent (SheafOfModules.unit
        (TauCeti.SheafOfModules.ringCatSheaf X₂.sheaf)) :=
      AlgebraicGeometry.Scheme.isCoherent_unit X₂
    have : SheafOfModules.IsCoherent D.E := D.isCoherentE
    have : D.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent D.E
    let E₂ : X₂.Modules := (SheafOfModules.symmetricPower X₂.sheaf 2).obj D.E
    let lin₂ := sym2Linearization x₂ D.E D.linearization
    let D₀ : QuasicoherentSheaf X₂ := ⟨D.E, this⟩
    ∃ (L : InvertibleSheaf D.compactification.Xbar)
      (lin : CoherentLinearizationGeneral (G := 𝐆[K]) D.compactification.p L.obj)
      (linM : CoherentLinearizationGeneral (G := 𝐆[K]) D.compactification.p
        ((Scheme.Modules.pullback D.pi₂.left).obj E₂))
      (s : (Scheme.Modules.pullback D.pi₂.left).obj E₂ ⟶ L.obj),
      IsSheafRelativelyAmple D.pi₂.left L ∧ Epi s ∧
      (∃ (hE₂ : E₂.IsQuasicoherent), Nonempty (L.obj ≅ (Scheme.Modules.pullback
        ((D.projectiveEmbedding.left ≫ quadraticVeroneseMap D₀) ≫
          (projectiveBundleIsoRelativeProj (⟨E₂, hE₂⟩ : QuasicoherentSheaf X₂)).hom)).obj
        (((gradedSymmetricAlgebra X₂).obj
          (⟨E₂, hE₂⟩ : QuasicoherentSheaf X₂)).obj.relativeProjTwistingSheaf 1))) ∧
      (let aY := (Over.forget 𝐒[K]).map
          (ModObj.smul (M := 𝐆[K]) (X := Over.mk D.compactification.p))
       let qY := (Over.forget 𝐒[K]).map (snd 𝐆[K] (Over.mk D.compactification.p))
       let aX := (Over.forget 𝐒[K]).map (ModObj.smul (M := 𝐆[K]) (X := Over.mk x₂))
       let qX := (Over.forget 𝐒[K]).map (snd 𝐆[K] (Over.mk x₂))
       let Gπ := (Over.forget 𝐒[K]).map (𝐆[K] ◁ D.pi₂)
       ∃ (hjA : aY ≫ D.pi₂.left = Gπ ≫ aX) (hjQ : Gπ ≫ qX = qY ≫ D.pi₂.left),
         let ψ := lin₂.pullbackIso.hom
         let Φ : (Scheme.Modules.pullback aY).obj ((Scheme.Modules.pullback D.pi₂.left).obj E₂) ⟶
             (Scheme.Modules.pullback qY).obj ((Scheme.Modules.pullback D.pi₂.left).obj E₂) :=
           (Scheme.Modules.pullbackComp aY D.pi₂.left).hom.app E₂ ≫
             (Scheme.Modules.pullbackCongr hjA).hom.app E₂ ≫
             (Scheme.Modules.pullbackComp Gπ aX).inv.app E₂ ≫
             (Scheme.Modules.pullback Gπ).map ψ ≫
             (Scheme.Modules.pullbackComp Gπ qX).hom.app E₂ ≫
             (Scheme.Modules.pullbackCongr hjQ).hom.app E₂ ≫
             (Scheme.Modules.pullbackComp qY D.pi₂.left).inv.app E₂
         linM.pullbackIso.hom = Φ ∧
         (Scheme.Modules.pullback aY).map s ≫ lin.pullbackIso.hom =
           linM.pullbackIso.hom ≫ (Scheme.Modules.pullback qY).map s) ∧
      (∃ (hE₂ : E₂.IsQuasicoherent),
        letI := hE₂
        let F : QuasicoherentSheaf X₂ := ⟨E₂, hE₂⟩
        let i' := (D.projectiveEmbedding.left ≫ quadraticVeroneseMap D₀) ≫
          (projectiveBundleIsoRelativeProj F).hom
        ∃ eL : L.obj ≅ (Scheme.Modules.pullback i').obj
            (((gradedSymmetricAlgebra X₂).obj F).obj.relativeProjTwistingSheaf 1),
          ∀ hp : i' ≫ ((gradedSymmetricAlgebra X₂).obj F).obj.relativeProjToBase = D.pi₂.left,
            s ≫ eL.hom = (Scheme.Modules.pullbackCongr hp).inv.app E₂ ≫
              (Scheme.Modules.pullbackComp i' _).inv.app E₂ ≫
              (Scheme.Modules.pullback i').map (HodgeAtoms.Stack.relProjDegreeOneQuotient F)) := by
  let := D.actionVbar
  let := D.actionX₂
  let := D.actionBundle
  have : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian x₂
  have : SheafOfModules.IsCoherent (SheafOfModules.unit
      (TauCeti.SheafOfModules.ringCatSheaf X₂.sheaf)) :=
    AlgebraicGeometry.Scheme.isCoherent_unit X₂
  have : SheafOfModules.IsCoherent D.E := D.isCoherentE
  have hqc : D.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent D.E
  have : IsProper D.compactification.p := inferInstance
  have : IsLocallyNoetherian D.compactification.Xbar :=
    LocallyOfFiniteType.isLocallyNoetherian D.compactification.p
  have : IsLocallyNoetherian (Over.mk D.compactification.p).left :=
    ‹IsLocallyNoetherian D.compactification.Xbar›
  have hw : D.pi₂.left ≫ x₂ = D.compactification.p := Over.w D.pi₂
  have : IsProper (D.pi₂.left ≫ x₂) := hw.symm ▸ ‹IsProper D.compactification.p›
  have : IsProper D.pi₂.left := IsProper.of_comp D.pi₂.left x₂
  have : IsClosedImmersion D.projectiveEmbedding.left := D.projectiveEmbedding_closedImmersion
  obtain ⟨-, -, L, ⟨eL⟩, hample⟩ := exists_relativelyAmple_of_veronese_embedding D.E D.pi₂.left
    D.projectiveEmbedding.left D.projectiveEmbedding_over_X₂
  let E₂ : X₂.Modules := (SheafOfModules.symmetricPower X₂.sheaf 2).obj D.E
  let D₀ : QuasicoherentSheaf X₂ := ⟨D.E, hqc⟩
  let lin₂ := sym2Linearization x₂ D.E D.linearization
  have : SheafOfModules.IsCoherent E₂ := lin₂.isCoherent
  have hE₂ : E₂.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent E₂
  let j := D.projectiveEmbedding.left ≫ quadraticVeroneseMap D₀
  have hj : j ≫ Scheme.Modules.projectiveBundleπ E₂ = D.pi₂.left := by
    rw [Category.assoc, quadraticVeroneseMap_overBase D₀]
    exact D.projectiveEmbedding_over_X₂
  let Gπ := (Over.forget 𝐒[K]).map (𝐆[K] ◁ D.pi₂)
  have hjQ : Gπ ≫ (Over.forget 𝐒[K]).map (snd 𝐆[K] (Over.mk x₂)) =
      (Over.forget 𝐒[K]).map (snd 𝐆[K] (Over.mk D.compactification.p)) ≫ D.pi₂.left :=
    congrArg (Over.forget 𝐒[K]).map (whiskerLeft_snd 𝐆[K] D.pi₂)
  have hjA : (Over.forget 𝐒[K]).map
        (ModObj.smul (M := 𝐆[K]) (X := Over.mk D.compactification.p)) ≫ D.pi₂.left =
      Gπ ≫ (Over.forget 𝐒[K]).map (ModObj.smul (M := 𝐆[K]) (X := Over.mk x₂)) := by
    rw [D.actionX₂_trivial, hjQ]
    exact congrArg (Over.forget 𝐒[K]).map D.pi₂_invariant
  have hjF : Gπ ≫ (fst 𝐆[K] (Over.mk x₂)).left =
      (fst 𝐆[K] (Over.mk D.compactification.p)).left :=
    congrArg CommaMorphism.left (whiskerLeft_fst 𝐆[K] D.pi₂)
  have hN : SheafOfModules.IsCoherent L.obj := qc_finite_type_is_coherent_module L.obj
  have hres := exists_canonical_linearization_of_equivariant_projectiveBundle x₂ E₂ lin₂
    D.compactification.p D.pi₂.left hw Gπ hjA hjQ hjF j hj (fun f h1 h2 => by
      have := D.projectiveEmbedding_equivariant
      let π : Over.mk (D.E.projectiveBundleπ ≫ x₂) ⟶ Over.mk x₂ :=
        Over.homMk D.E.projectiveBundleπ rfl
      have hπ : D.projectiveEmbedding ≫ π = D.pi₂ :=
        Over.OverMorphism.ext D.projectiveEmbedding_over_X₂
      have hb := D.actionBundle_linearization
      dsimp only at hb
      rw [inducedProjectiveBundleAction_eq_inducedProjectiveBundleActionGeneral] at hb
      have hsq : (Over.forget 𝐒[K]).map (snd 𝐆[K] (Over.mk (D.E.projectiveBundleπ ≫ x₂))) ≫
            D.E.projectiveBundleπ =
          (Over.forget 𝐒[K]).map (𝐆[K] ◁ π) ≫
            (Over.forget 𝐒[K]).map (snd 𝐆[K] (Over.mk x₂)) :=
        (congrArg (Over.forget 𝐒[K]).map (whiskerLeft_snd 𝐆[K] π)).symm
      let f₀ := (Over.forget 𝐒[K]).map (𝐆[K] ◁ D.projectiveEmbedding) ≫
        pullback.lift _ _ hsq
      have h0 : (Over.forget 𝐒[K]).map
            (ModObj.smul (M := 𝐆[K]) (X := Over.mk D.compactification.p)) ≫
            D.projectiveEmbedding.left =
          f₀ ≫ inducedProjectiveBundleActionGeneral x₂ D.E D.linearization := by
        refine (congrArg (Over.forget 𝐒[K]).map
          (IsModHom.smul_hom (f := D.projectiveEmbedding))).trans ?_
        rw [Functor.map_comp, hb, Category.assoc]
        rfl
      have hv : inducedProjectiveBundleActionGeneral x₂ D.E D.linearization ≫
            quadraticVeroneseMap D₀ =
          pullback.map D.E.projectiveBundleπ
            ((Over.forget 𝐒[K]).map (snd 𝐆[K] (Over.mk x₂))) E₂.projectiveBundleπ
            ((Over.forget 𝐒[K]).map (snd 𝐆[K] (Over.mk x₂))) (quadraticVeroneseMap D₀) (𝟙 _) (𝟙 _)
            (by simpa using (quadraticVeroneseMap_overBase D₀).symm) (by simp) ≫
            inducedProjectiveBundleActionGeneral x₂ E₂ lin₂ :=
        (ProjectiveBundleActionCommutation_iff x₂ D.E E₂ D.linearization lin₂ _
          (quadraticVeroneseMap_overBase D₀)).1
          (quadraticVeroneseMap_equivariant x₂ D.E D.linearization)
      have hf₀ : f₀ ≫ pullback.map D.E.projectiveBundleπ
            ((Over.forget 𝐒[K]).map (snd 𝐆[K] (Over.mk x₂))) E₂.projectiveBundleπ
            ((Over.forget 𝐒[K]).map (snd 𝐆[K] (Over.mk x₂))) (quadraticVeroneseMap D₀) (𝟙 _) (𝟙 _)
            (by simpa using (quadraticVeroneseMap_overBase D₀).symm) (by simp) = f := by
        apply pullback.hom_ext
        · rw [h1]
          simp only [f₀, j, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
          rw [← Category.assoc, ← Functor.map_comp, whiskerLeft_snd, Functor.map_comp,
            Category.assoc]
          rfl
        · rw [h2]
          simp only [f₀, Category.assoc, pullback.lift_snd, Category.comp_id]
          rw [← Functor.map_comp, ← whiskerLeft_comp, hπ]
      rw [show j = D.projectiveEmbedding.left ≫ quadraticVeroneseMap D₀ from rfl,
        ← Category.assoc, h0, Category.assoc, hv, ← Category.assoc, hf₀])
    L.obj hN eL
  obtain ⟨s, linM, lin, hs, hΦ, hc, hcan⟩ := hres
  exact ⟨L, lin, linM, s, hample, hs, ⟨hE₂, ⟨eL⟩⟩, ⟨hjA, hjQ, hΦ, hc⟩, hE₂, eL, hcan⟩

/-- The compactified cobordism carries a relatively ample invertible sheaf over `X₂` with a
linearization of the torus action, namely the restriction of `O(1)` on `P(Sym² E)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.compactification_linearized_ample"]
theorem exists_linearized_relativelyAmple_of_compactifiedCobordism
    {K : Type} [Field K] [IsAlgClosed K]
    {V : Scheme.{0}} (v : V ⟶ 𝐒[K])
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆[K] (Over.mk v)]
    {X₁ X₂ : Scheme.{0}} (x₁ : X₁ ⟶ 𝐒[K]) (x₂ : X₂ ⟶ 𝐒[K])
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (D : CompactifiedCobordism v normal x₁ x₂ φ hφ B) :
    letI := D.actionVbar
    letI := D.actionX₂
    have : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian x₂
    have : SheafOfModules.IsCoherent (SheafOfModules.unit
        (TauCeti.SheafOfModules.ringCatSheaf X₂.sheaf)) :=
      AlgebraicGeometry.Scheme.isCoherent_unit X₂
    have : SheafOfModules.IsCoherent D.E := D.isCoherentE
    have : D.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent D.E
    let E₂ : X₂.Modules := (SheafOfModules.symmetricPower X₂.sheaf 2).obj D.E
    let lin₂ := sym2Linearization x₂ D.E D.linearization
    let D₀ : QuasicoherentSheaf X₂ := ⟨D.E, this⟩
    ∃ (L : InvertibleSheaf D.compactification.Xbar)
      (lin : CoherentLinearizationGeneral (G := 𝐆[K]) D.compactification.p L.obj)
      (linM : CoherentLinearizationGeneral (G := 𝐆[K]) D.compactification.p
        ((Scheme.Modules.pullback D.pi₂.left).obj E₂))
      (s : (Scheme.Modules.pullback D.pi₂.left).obj E₂ ⟶ L.obj),
      IsSheafRelativelyAmple D.pi₂.left L ∧ Epi s ∧
      (∃ (hE₂ : E₂.IsQuasicoherent), Nonempty (L.obj ≅ (Scheme.Modules.pullback
        ((D.projectiveEmbedding.left ≫ quadraticVeroneseMap D₀) ≫
          (projectiveBundleIsoRelativeProj (⟨E₂, hE₂⟩ : QuasicoherentSheaf X₂)).hom)).obj
        (((gradedSymmetricAlgebra X₂).obj
          (⟨E₂, hE₂⟩ : QuasicoherentSheaf X₂)).obj.relativeProjTwistingSheaf 1))) ∧
      (let aY := (Over.forget 𝐒[K]).map
          (ModObj.smul (M := 𝐆[K]) (X := Over.mk D.compactification.p))
       let qY := (Over.forget 𝐒[K]).map (snd 𝐆[K] (Over.mk D.compactification.p))
       let aX := (Over.forget 𝐒[K]).map (ModObj.smul (M := 𝐆[K]) (X := Over.mk x₂))
       let qX := (Over.forget 𝐒[K]).map (snd 𝐆[K] (Over.mk x₂))
       let Gπ := (Over.forget 𝐒[K]).map (𝐆[K] ◁ D.pi₂)
       ∃ (hjA : aY ≫ D.pi₂.left = Gπ ≫ aX) (hjQ : Gπ ≫ qX = qY ≫ D.pi₂.left),
         let ψ := lin₂.pullbackIso.hom
         let Φ : (Scheme.Modules.pullback aY).obj ((Scheme.Modules.pullback D.pi₂.left).obj E₂) ⟶
             (Scheme.Modules.pullback qY).obj ((Scheme.Modules.pullback D.pi₂.left).obj E₂) :=
           (Scheme.Modules.pullbackComp aY D.pi₂.left).hom.app E₂ ≫
             (Scheme.Modules.pullbackCongr hjA).hom.app E₂ ≫
             (Scheme.Modules.pullbackComp Gπ aX).inv.app E₂ ≫
             (Scheme.Modules.pullback Gπ).map ψ ≫
             (Scheme.Modules.pullbackComp Gπ qX).hom.app E₂ ≫
             (Scheme.Modules.pullbackCongr hjQ).hom.app E₂ ≫
             (Scheme.Modules.pullbackComp qY D.pi₂.left).inv.app E₂
         linM.pullbackIso.hom = Φ ∧
         (Scheme.Modules.pullback aY).map s ≫ lin.pullbackIso.hom =
           linM.pullbackIso.hom ≫ (Scheme.Modules.pullback qY).map s) := by
  obtain ⟨L, lin, linM, s, hample, hs, he, hrest, -⟩ :=
    exists_canonical_linearized_relativelyAmple_of_compactifiedCobordism v normal x₁ x₂ φ hφ B D
  exact ⟨L, lin, linM, s, hample, hs, he, hrest⟩

end HodgeAtoms
