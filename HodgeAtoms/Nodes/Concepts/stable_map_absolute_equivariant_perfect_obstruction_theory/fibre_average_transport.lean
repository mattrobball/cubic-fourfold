module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.etale_square_pasting
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso.api
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.derived_descent_restriction
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.restricted_naturality
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.inverse_pullback
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.module_pullback
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.derived_pullback_homology_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.ringed_topos_derived_equivalence_of_modules

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
attribute [local instance high] smallEtaleHasDerivedCategory
attribute [local instance] Pseudofunctor.StrongTrans.homCategory

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _

/-- Pasting two equality 2-cells in the bicategory of stacks in groupoids produces the equality
2-cell between the outer composites. -/
theorem pasteSquareCells_eqToIso
    {F X F' X' F'' X'' : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {f : StackInGroupoids.Hom X' X}
    {g : StackInGroupoids.Hom F' F} {i' : StackInGroupoids.Hom F' X'}
    {f' : StackInGroupoids.Hom X'' X'} {g' : StackInGroupoids.Hom F'' F'}
    {i'' : StackInGroupoids.Hom F'' X''}
    (e₁ : g.vcomp i = i'.vcomp f) (e₂ : g'.vcomp i' = i''.vcomp f')
    (e₃ : (g'.vcomp g).vcomp i = i''.vcomp (f'.vcomp f)) :
    pasteSquareCells (eqc e₁) (eqc e₂) = eqc e₃ := by
  have heq_app : ∀ {A B : StackInGroupoids.{u}} {u v : StackInGroupoids.Hom A B}
      (e : u = v) (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : A.toSchPseudofunctor.obj V),
      HEq (((eqc e).hom.as.app V).toNatTrans.app x) (𝟙 ((u.app V).toFunctor.obj x)) := by
    intro A B u v e V x
    subst e
    exact HEq.rfl
  have hassoc : ∀ {A B C D : StackInGroupoids.{u}}
      (a : StackInGroupoids.Hom A B) (b : StackInGroupoids.Hom B C)
      (c : StackInGroupoids.Hom C D),
      Pseudofunctor.StrongTrans.associator a b c = eqc (strongTrans_vcomp_assoc a b c) := by
    intro A B C D a b c
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro V
    ext x
    exact (eq_of_heq (heq_app (strongTrans_vcomp_assoc a b c) V x)).symm
  have hwl : ∀ {A B C : StackInGroupoids.{u}} (a : StackInGroupoids.Hom A B)
      {b₁ b₂ : StackInGroupoids.Hom B C} (e : b₁ = b₂),
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a (eqc e) =
        eqc (congrArg (fun k => a.vcomp k) e) := by
    intro A B C a b₁ b₂ e
    subst e
    apply Iso.ext
    exact Bicategory.whiskerLeft_id (B := SchPseudofunctor.{u}) a b₁
  have hwr : ∀ {A B C : StackInGroupoids.{u}} {a₁ a₂ : StackInGroupoids.Hom A B}
      (e : a₁ = a₂) (b : StackInGroupoids.Hom B C),
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (eqc e) b =
        eqc (congrArg (fun k => k.vcomp b) e) := by
    intro A B C a₁ a₂ e b
    subst e
    apply Iso.ext
    exact Bicategory.id_whiskerRight (B := SchPseudofunctor.{u}) a₁ b
  have hsymm : ∀ {A B : StackInGroupoids.{u}} {u v : StackInGroupoids.Hom A B} (e : u = v),
      (eqc e).symm = eqc e.symm := by
    intro A B u v e
    subst e
    rfl
  dsimp only [pasteSquareCells]
  rw [hassoc g' g i, hwl g' e₁, hassoc g' i' f, hwr e₂ f, hassoc i'' f' f, hsymm]
  simp only [eqToIso_trans]

/-- Pull back an `EquivariantActionGroupoidDescent` datum along a strict action-groupoid
morphism `(id_X, h, hh)` between two actions `a₁` of `G₁` and `a₂` of `G₂` on `X` over `S`. -/
theorem actionTransport_exists_restrictDescent {S : Scheme.{u}}
    (G₁ G₂ : Grp (Over S))
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (a₁ : DmStackGroupAction (G := G₁.X) X toBase)
    (a₂ : DmStackGroupAction (G := G₂.X) X toBase)
    (hProd₁ : IsDeligneMumford (groupSchemeActionProduct G₁.X ⟨X, toBase⟩).X)
    (hProd₂ : IsDeligneMumford (groupSchemeActionProduct G₂.X ⟨X, toBase⟩).X)
    (hTriple₁ : IsDeligneMumford (tripDom (G := G₁.X) toBase))
    (hTriple₂ : IsDeligneMumford (tripDom (G := G₂.X) toBase))
    (h : StackInGroupoids.Hom (groupSchemeActionProduct G₁.X ⟨X, toBase⟩).X
      (groupSchemeActionProduct G₂.X ⟨X, toBase⟩).X)
    (hh : StackInGroupoids.Hom (tripDom (G := G₁.X) toBase)
      (tripDom (G := G₂.X) toBase))
    (h_proj : h.vcomp (groupSchemeActionProjectionPseudofunctor G₂.X ⟨X, toBase⟩) =
      groupSchemeActionProjectionPseudofunctor G₁.X ⟨X, toBase⟩)
    (h_smul : h.vcomp a₂.smul = a₁.smul)
    (h_unit : a₁.unitMap.vcomp h = a₂.unitMap)
    (h_faceDrop : a₁.faceDrop.vcomp h = hh.vcomp a₂.faceDrop)
    (h_mulWhisker : a₁.mulWhisker.vcomp h = hh.vcomp a₂.mulWhisker)
    (h_actWhisker : (a₁.assoc.vcomp a₁.actWhisker).vcomp h =
      hh.vcomp (a₂.assoc.vcomp a₂.actWhisker))
    (hbefore_eq : (groupSchemeActionProjectionPseudofunctor G₁.X ⟨X, toBase⟩).vcomp
        (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) =
      h.vcomp (groupSchemeActionProjectionPseudofunctor G₂.X ⟨X, toBase⟩))
    (hafter_eq : a₁.smul.vcomp (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) =
      h.vcomp a₂.smul)
    (M : DerivedCategory.{u + 1} (DifferentialStackModules X))
    (dM : EquivariantActionGroupoidDescent S G₂.X hX a₂ M hProd₂ (smallEtaleHasDerivedCategory _)
      hTriple₂ (smallEtaleHasDerivedCategory _)) :
    ∃ dM₁ : EquivariantActionGroupoidDescent S G₁.X hX a₁
        ((@dmStackDerivedPullback X X (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX
          (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).obj M)
        hProd₁ (smallEtaleHasDerivedCategory _) hTriple₁ (smallEtaleHasDerivedCategory _),
      dM₁.descentIso =
        fixedObstructionDescentIso (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) h
          (groupSchemeActionProjectionPseudofunctor G₂.X ⟨X, toBase⟩) a₂.smul
          (groupSchemeActionProjectionPseudofunctor G₁.X ⟨X, toBase⟩) a₁.smul
          (eqc hbefore_eq) (eqc hafter_eq)
          hX hX hProd₂ hProd₁ M dM.descentIso := by
  let idX : StackInGroupoids.Hom X X := Pseudofunctor.StrongTrans.id X.toSchPseudofunctor
  let p₁ : StackInGroupoids.Hom (groupSchemeActionProduct G₁.X ⟨X, toBase⟩).X X :=
    groupSchemeActionProjectionPseudofunctor G₁.X ⟨X, toBase⟩
  let p₂ : StackInGroupoids.Hom (groupSchemeActionProduct G₂.X ⟨X, toBase⟩).X X :=
    groupSchemeActionProjectionPseudofunctor G₂.X ⟨X, toBase⟩
  let IdF := dmStackDerivedPullback idX hX hX
  let ε : IdF ≅ 𝟭 _ := dmDerivedPullbackIdentityIso X hX
  have vcomp_id : ∀ {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B),
      f.vcomp (Pseudofunctor.StrongTrans.id B.toSchPseudofunctor) = f :=
    fun f => @Category.comp_id StackInGroupoids.{u} stackInGroupoidsCategory _ _ f
  have id_vcomp : ∀ {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B),
      (Pseudofunctor.StrongTrans.id A.toSchPseudofunctor).vcomp f = f :=
    fun f => @Category.id_comp StackInGroupoids.{u} stackInGroupoidsCategory _ _ f
  have hv : ∀ {A B C D : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B)
      (g : StackInGroupoids.Hom B C) (k : StackInGroupoids.Hom C D),
      (f.vcomp g).vcomp k = f.vcomp (g.vcomp k) :=
    fun f g k => @Category.assoc StackInGroupoids.{u} stackInGroupoidsCategory _ _ _ _ f g k
  have hp : h.vcomp p₂ = p₁ := h_proj
  have hbefore_eq' : p₁.vcomp idX = h.vcomp p₂ := hbefore_eq
  have hafter_eq' : a₁.smul.vcomp idX = h.vcomp a₂.smul := hafter_eq
  have hcu_eq : a₁.unitMap.vcomp h = idX.vcomp a₂.unitMap :=
    h_unit.trans (id_vcomp a₂.unitMap).symm
  let before : Cell((groupSchemeActionProduct G₁.X ⟨X, toBase⟩).X, X; p₁.vcomp idX, h.vcomp p₂) :=
    eqc hbefore_eq'
  let after : Cell((groupSchemeActionProduct G₁.X ⟨X, toBase⟩).X, X; a₁.smul.vcomp idX, h.vcomp a₂.smul) :=
    eqc hafter_eq'
  let cu : Cell(X, (groupSchemeActionProduct G₂.X ⟨X, toBase⟩).X; a₁.unitMap.vcomp h, idX.vcomp a₂.unitMap) :=
    eqc hcu_eq
  let c₀ : Cell(tripDom (G := G₁.X) toBase, (groupSchemeActionProduct G₂.X ⟨X, toBase⟩).X;
      a₁.faceDrop.vcomp h, hh.vcomp a₂.faceDrop) := eqc h_faceDrop
  let c₁ : Cell(tripDom (G := G₁.X) toBase, (groupSchemeActionProduct G₂.X ⟨X, toBase⟩).X;
      a₁.mulWhisker.vcomp h, hh.vcomp a₂.mulWhisker) := eqc h_mulWhisker
  let c₂ : Cell(tripDom (G := G₁.X) toBase, (groupSchemeActionProduct G₂.X ⟨X, toBase⟩).X;
      (a₁.assoc.vcomp a₁.actWhisker).vcomp h, hh.vcomp (a₂.assoc.vcomp a₂.actWhisker)) :=
    eqc h_actWhisker
  have hwl : ∀ {A B C : StackInGroupoids.{u}} (q : StackInGroupoids.Hom A B)
      {b₁ b₂ : StackInGroupoids.Hom B C} (e : b₁ = b₂),
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) q (eqc e) =
        eqc (congrArg (fun k => q.vcomp k) e) := by
    intro A B C q b₁ b₂ e
    subst e
    apply Iso.ext
    exact Bicategory.whiskerLeft_id (B := SchPseudofunctor.{u}) q b₁
  have hface₁ : a₁.faceDrop.vcomp a₁.smul = (a₁.assoc.vcomp a₁.actWhisker).vcomp p₁ := by
    calc a₁.faceDrop.vcomp a₁.smul
        = a₁.faceDrop.vcomp (h.vcomp a₂.smul) := by rw [← h_smul]
      _ = (a₁.faceDrop.vcomp h).vcomp a₂.smul := (hv _ _ _).symm
      _ = (hh.vcomp a₂.faceDrop).vcomp a₂.smul := by rw [h_faceDrop]
      _ = hh.vcomp (a₂.faceDrop.vcomp a₂.smul) := hv _ _ _
      _ = hh.vcomp ((a₂.assoc.vcomp a₂.actWhisker).vcomp p₂) := by rw [dM.faceDropAction]
      _ = (hh.vcomp (a₂.assoc.vcomp a₂.actWhisker)).vcomp p₂ := (hv _ _ _).symm
      _ = ((a₁.assoc.vcomp a₁.actWhisker).vcomp h).vcomp p₂ := by rw [← h_actWhisker]
      _ = (a₁.assoc.vcomp a₁.actWhisker).vcomp (h.vcomp p₂) := hv _ _ _
      _ = (a₁.assoc.vcomp a₁.actWhisker).vcomp p₁ := by rw [hp]
  refine ⟨
    { quasicoherent :=
        isDmSmallQcoh_of_retract hX dM.quasicoherent (ε.hom.app M) (ε.inv.app M) (ε.hom_inv_id_app M)
      descentIso :=
        fixedObstructionDescentIso idX h p₂ a₂.smul p₁ a₁.smul before after hX hX hProd₂ hProd₁
          M dM.descentIso
      faceDropAction := hface₁
      descentCocycle := by
        have hcoc₂ := dM.descentCocycle
        rw [actionGroupoidCocycleIso_eq S G₂.X hX inferInstance a₂ M hProd₂ inferInstance hTriple₂
          inferInstance dM.faceDropAction] at hcoc₂
        rw [actionGroupoidCocycleIso_eq S G₁.X hX inferInstance a₁ (IdF.obj M) hProd₁ inferInstance
          hTriple₁ inferInstance hface₁]
        have H₀₁ : a₂.mulWhisker.vcomp p₂ = a₂.faceDrop.vcomp p₂ :=
          a₂.mulWhisker_snd.trans a₂.faceDrop_snd.symm
        have H₀₂ : a₂.faceDrop.vcomp a₂.smul = (a₂.assoc.vcomp a₂.actWhisker).vcomp p₂ :=
          dM.faceDropAction
        have H₂₁ : (a₂.assoc.vcomp a₂.actWhisker).vcomp a₂.smul = a₂.mulWhisker.vcomp a₂.smul :=
          a₂.mul_smul.symm
        have E₀₁ : a₁.mulWhisker.vcomp p₁ = a₁.faceDrop.vcomp p₁ :=
          a₁.mulWhisker_snd.trans a₁.faceDrop_snd.symm
        have E₂₁ : (a₁.assoc.vcomp a₁.actWhisker).vcomp a₁.smul = a₁.mulWhisker.vcomp a₁.smul :=
          a₁.mul_smul.symm
        refine fixedObstructionDescentIso_cocycle idX h p₂ a₂.smul p₁ a₁.smul before after
          hX hX hProd₂ hProd₁ hTriple₁ hTriple₂ hh c₀ c₁ c₂ H₀₁ H₀₂ H₂₁ E₀₁ hface₁ E₂₁
          ?_ ?_ ?_ M dM.descentIso hcoc₂
        · rw [pasteSquareCells_eqToIso hbefore_eq' h_mulWhisker
              (by rw [vcomp_id, ← hp, ← hv, h_mulWhisker, hv]),
            pasteSquareCells_eqToIso hbefore_eq' h_faceDrop
              (by rw [vcomp_id, ← hp, ← hv, h_faceDrop, hv]),
            hwl hh H₀₁, eqToIso_trans, eqToIso_trans]
        · rw [pasteSquareCells_eqToIso hafter_eq' h_faceDrop
              (by rw [vcomp_id, ← h_smul, ← hv, h_faceDrop, hv]),
            pasteSquareCells_eqToIso hbefore_eq' h_actWhisker
              (by rw [vcomp_id, ← hp, ← hv, h_actWhisker, hv]),
            hwl hh H₀₂, eqToIso_trans, eqToIso_trans]
        · rw [pasteSquareCells_eqToIso hafter_eq' h_actWhisker
              (by rw [vcomp_id, ← h_smul, ← hv, h_actWhisker, hv]),
            pasteSquareCells_eqToIso hafter_eq' h_mulWhisker
              (by rw [vcomp_id, ← h_smul, ← hv, h_mulWhisker, hv]),
            hwl hh H₂₁, eqToIso_trans, eqToIso_trans]
      descentUnit := by
        have hun₂ := dM.descentUnit
        rw [actionGroupoidUnitIso_eq S G₂.X hX inferInstance a₂ M hProd₂ inferInstance] at hun₂
        rw [actionGroupoidUnitIso_eq S G₁.X hX inferInstance a₁ (IdF.obj M) hProd₁ inferInstance]
        refine fixedObstructionDescentIso_unit idX h p₂ a₂.smul p₁ a₁.smul before after
          hX hX hProd₂ hProd₁ cu a₂.unitMap_snd a₂.one_smul a₁.unitMap_snd a₁.one_smul
          ?_ M dM.descentIso hun₂
        rw [pasteSquareCells_eqToIso hbefore_eq' hcu_eq
            (by rw [vcomp_id, id_vcomp, ← hp, ← hv, h_unit]),
          pasteSquareCells_eqToIso hafter_eq' hcu_eq
            (by rw [vcomp_id, id_vcomp, ← h_smul, ← hv, h_unit]),
          hwl idX a₂.unitMap_snd, hwl idX a₂.one_smul,
          eqToIso_trans, eqToIso_trans, eqToIso_trans] }, rfl⟩

/-- Transport the fibre-averaging problem across a strict action-groupoid isomorphism
`(id_X, h, hh)` between two actions `a₁` of `G₁` and `a₂` of `G₂` on the same Deligne–Mumford
stack `X` over `S`. -/
theorem splitTorusFibreAverage_of_actionTransport {S : Scheme.{u}}
    (G₁ G₂ : Grp (Over S))
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (a₁ : DmStackGroupAction (G := G₁.X) X toBase)
    (a₂ : DmStackGroupAction (G := G₂.X) X toBase)
    (hProd₁ : IsDeligneMumford (groupSchemeActionProduct G₁.X ⟨X, toBase⟩).X)
    (hProd₂ : IsDeligneMumford (groupSchemeActionProduct G₂.X ⟨X, toBase⟩).X)
    (hTriple₁ : IsDeligneMumford (tripDom (G := G₁.X) toBase))
    (hTriple₂ : IsDeligneMumford (tripDom (G := G₂.X) toBase))
    (h : StackInGroupoids.Hom (groupSchemeActionProduct G₁.X ⟨X, toBase⟩).X
      (groupSchemeActionProduct G₂.X ⟨X, toBase⟩).X)
    (hInv : StackInGroupoids.Hom (groupSchemeActionProduct G₂.X ⟨X, toBase⟩).X
      (groupSchemeActionProduct G₁.X ⟨X, toBase⟩).X)
    (hh : StackInGroupoids.Hom (tripDom (G := G₁.X) toBase)
      (tripDom (G := G₂.X) toBase))
    (h_hInv : h.vcomp hInv = Pseudofunctor.StrongTrans.id _)
    (hInv_h : hInv.vcomp h = Pseudofunctor.StrongTrans.id _)
    (h_proj : h.vcomp (groupSchemeActionProjectionPseudofunctor G₂.X ⟨X, toBase⟩) =
      groupSchemeActionProjectionPseudofunctor G₁.X ⟨X, toBase⟩)
    (h_smul : h.vcomp a₂.smul = a₁.smul)
    (h_unit : a₁.unitMap.vcomp h = a₂.unitMap)
    (h_faceDrop : a₁.faceDrop.vcomp h = hh.vcomp a₂.faceDrop)
    (h_mulWhisker : a₁.mulWhisker.vcomp h = hh.vcomp a₂.mulWhisker)
    (h_actWhisker : (a₁.assoc.vcomp a₁.actWhisker).vcomp h =
      hh.vcomp (a₂.assoc.vcomp a₂.actWhisker))
    (havg₁ : ∀ (K₁ E₁ L₁ B₁ : DerivedCategory.{u + 1} (DifferentialStackModules X))
      (dK₁ : EquivariantActionGroupoidDescent S G₁.X hX a₁ K₁ hProd₁ (smallEtaleHasDerivedCategory _)
        hTriple₁ (smallEtaleHasDerivedCategory _))
      (dE₁ : EquivariantActionGroupoidDescent S G₁.X hX a₁ E₁ hProd₁ (smallEtaleHasDerivedCategory _)
        hTriple₁ (smallEtaleHasDerivedCategory _))
      (dL₁ : EquivariantActionGroupoidDescent S G₁.X hX a₁ L₁ hProd₁ (smallEtaleHasDerivedCategory _)
        hTriple₁ (smallEtaleHasDerivedCategory _))
      (dB₁ : EquivariantActionGroupoidDescent S G₁.X hX a₁ B₁ hProd₁ (smallEtaleHasDerivedCategory _)
        hTriple₁ (smallEtaleHasDerivedCategory _))
      (i₁ : K₁ ⟶ E₁) (u₁ : K₁ ⟶ L₁) (φ₁ : E₁ ⟶ B₁) (r₁ : L₁ ⟶ B₁),
      IsEquivariantDerivedHom hX a₁ dE₁ dB₁ φ₁ →
      IsEquivariantDerivedHom hX a₁ dL₁ dB₁ r₁ →
      i₁ ≫ φ₁ = u₁ ≫ r₁ →
      (∀ j : ℤ,
        (DerivedCategory.homologyFunctor (DifferentialStackModules (groupSchemeActionProduct G₁.X ⟨X, toBase⟩).X) j).map
          ((@dmStackDerivedPullback X (groupSchemeActionProduct G₁.X ⟨X, toBase⟩).X
            (groupSchemeActionProjectionPseudofunctor G₁.X ⟨X, toBase⟩) hX hProd₁
            (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).map i₁ ≫
            dE₁.descentIso.hom) =
        (DerivedCategory.homologyFunctor (DifferentialStackModules (groupSchemeActionProduct G₁.X ⟨X, toBase⟩).X) j).map
          (dK₁.descentIso.hom ≫ (@dmStackDerivedPullback X (groupSchemeActionProduct G₁.X ⟨X, toBase⟩).X
            a₁.smul hX hProd₁ (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).map i₁)) →
      (∀ j : ℤ,
        (DerivedCategory.homologyFunctor (DifferentialStackModules (groupSchemeActionProduct G₁.X ⟨X, toBase⟩).X) j).map
          ((@dmStackDerivedPullback X (groupSchemeActionProduct G₁.X ⟨X, toBase⟩).X
            (groupSchemeActionProjectionPseudofunctor G₁.X ⟨X, toBase⟩) hX hProd₁
            (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).map u₁ ≫
            dL₁.descentIso.hom) =
        (DerivedCategory.homologyFunctor (DifferentialStackModules (groupSchemeActionProduct G₁.X ⟨X, toBase⟩).X) j).map
          (dK₁.descentIso.hom ≫ (@dmStackDerivedPullback X (groupSchemeActionProduct G₁.X ⟨X, toBase⟩).X
            a₁.smul hX hProd₁ (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).map u₁)) →
      ∃ (i₁' : K₁ ⟶ E₁) (u₁' : K₁ ⟶ L₁), i₁' ≫ φ₁ = u₁' ≫ r₁ ∧
        (∀ j, (DerivedCategory.homologyFunctor (DifferentialStackModules X) j).map i₁' =
          (DerivedCategory.homologyFunctor (DifferentialStackModules X) j).map i₁) ∧
        (∀ j, (DerivedCategory.homologyFunctor (DifferentialStackModules X) j).map u₁' =
          (DerivedCategory.homologyFunctor (DifferentialStackModules X) j).map u₁) ∧
        IsEquivariantDerivedHom hX a₁ dK₁ dE₁ i₁' ∧
        IsEquivariantDerivedHom hX a₁ dK₁ dL₁ u₁')
    (K E L B : DerivedCategory.{u + 1} (DifferentialStackModules X))
    (dK : EquivariantActionGroupoidDescent S G₂.X hX a₂ K hProd₂ (smallEtaleHasDerivedCategory _)
      hTriple₂ (smallEtaleHasDerivedCategory _))
    (dE : EquivariantActionGroupoidDescent S G₂.X hX a₂ E hProd₂ (smallEtaleHasDerivedCategory _)
      hTriple₂ (smallEtaleHasDerivedCategory _))
    (dL : EquivariantActionGroupoidDescent S G₂.X hX a₂ L hProd₂ (smallEtaleHasDerivedCategory _)
      hTriple₂ (smallEtaleHasDerivedCategory _))
    (dB : EquivariantActionGroupoidDescent S G₂.X hX a₂ B hProd₂ (smallEtaleHasDerivedCategory _)
      hTriple₂ (smallEtaleHasDerivedCategory _))
    (i : K ⟶ E) (u : K ⟶ L) (φ : E ⟶ B) (r_mor : L ⟶ B)
    (hφ : IsEquivariantDerivedHom hX a₂ dE dB φ)
    (hr : IsEquivariantDerivedHom hX a₂ dL dB r_mor)
    (hs : i ≫ φ = u ≫ r_mor)
    (hi : ∀ j : ℤ,
      (DerivedCategory.homologyFunctor (DifferentialStackModules (groupSchemeActionProduct G₂.X ⟨X, toBase⟩).X) j).map
        ((@dmStackDerivedPullback X (groupSchemeActionProduct G₂.X ⟨X, toBase⟩).X
          (groupSchemeActionProjectionPseudofunctor G₂.X ⟨X, toBase⟩) hX hProd₂
          (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).map i ≫
          dE.descentIso.hom) =
      (DerivedCategory.homologyFunctor (DifferentialStackModules (groupSchemeActionProduct G₂.X ⟨X, toBase⟩).X) j).map
        (dK.descentIso.hom ≫ (@dmStackDerivedPullback X (groupSchemeActionProduct G₂.X ⟨X, toBase⟩).X
          a₂.smul hX hProd₂ (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).map i))
    (hu : ∀ j : ℤ,
      (DerivedCategory.homologyFunctor (DifferentialStackModules (groupSchemeActionProduct G₂.X ⟨X, toBase⟩).X) j).map
        ((@dmStackDerivedPullback X (groupSchemeActionProduct G₂.X ⟨X, toBase⟩).X
          (groupSchemeActionProjectionPseudofunctor G₂.X ⟨X, toBase⟩) hX hProd₂
          (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).map u ≫
          dL.descentIso.hom) =
      (DerivedCategory.homologyFunctor (DifferentialStackModules (groupSchemeActionProduct G₂.X ⟨X, toBase⟩).X) j).map
        (dK.descentIso.hom ≫ (@dmStackDerivedPullback X (groupSchemeActionProduct G₂.X ⟨X, toBase⟩).X
          a₂.smul hX hProd₂ (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).map u)) :
    ∃ (i' : K ⟶ E) (u' : K ⟶ L), i' ≫ φ = u' ≫ r_mor ∧
      (∀ j, (DerivedCategory.homologyFunctor (DifferentialStackModules X) j).map i' =
        (DerivedCategory.homologyFunctor (DifferentialStackModules X) j).map i) ∧
      (∀ j, (DerivedCategory.homologyFunctor (DifferentialStackModules X) j).map u' =
        (DerivedCategory.homologyFunctor (DifferentialStackModules X) j).map u) ∧
      IsEquivariantDerivedHom hX a₂ dK dE i' ∧ IsEquivariantDerivedHom hX a₂ dK dL u' := by
  let idX : StackInGroupoids.Hom X X := Pseudofunctor.StrongTrans.id X.toSchPseudofunctor
  let p₁ : StackInGroupoids.Hom (groupSchemeActionProduct G₁.X ⟨X, toBase⟩).X X :=
    groupSchemeActionProjectionPseudofunctor G₁.X ⟨X, toBase⟩
  let p₂ : StackInGroupoids.Hom (groupSchemeActionProduct G₂.X ⟨X, toBase⟩).X X :=
    groupSchemeActionProjectionPseudofunctor G₂.X ⟨X, toBase⟩
  let IdF := dmStackDerivedPullback idX hX hX
  let ε : IdF ≅ 𝟭 _ := dmDerivedPullbackIdentityIso X hX
  let P₁ := dmStackDerivedPullback p₁ hX hProd₁
  let A₁ := dmStackDerivedPullback a₁.smul hX hProd₁
  let P₂ := dmStackDerivedPullback p₂ hX hProd₂
  let A₂ := dmStackDerivedPullback a₂.smul hX hProd₂
  let Hpull := dmStackDerivedPullback h hProd₂ hProd₁
  have hbefore_eq : p₁.vcomp idX = h.vcomp p₂ :=
    (@Category.comp_id StackInGroupoids.{u} stackInGroupoidsCategory _ _ p₁).trans h_proj.symm
  have hafter_eq : a₁.smul.vcomp idX = h.vcomp a₂.smul :=
    (@Category.comp_id StackInGroupoids.{u} stackInGroupoidsCategory _ _ a₁.smul).trans h_smul.symm
  let before : Cell((groupSchemeActionProduct G₁.X ⟨X, toBase⟩).X, X; p₁.vcomp idX, h.vcomp p₂) :=
    eqc hbefore_eq
  let after : Cell((groupSchemeActionProduct G₁.X ⟨X, toBase⟩).X, X; a₁.smul.vcomp idX, h.vcomp a₂.smul) :=
    eqc hafter_eq
  obtain ⟨dK₁, hdK₁⟩ := actionTransport_exists_restrictDescent G₁ G₂ hX a₁ a₂ hProd₁ hProd₂ hTriple₁
    hTriple₂ h hh h_proj h_smul h_unit h_faceDrop h_mulWhisker h_actWhisker hbefore_eq hafter_eq K dK
  obtain ⟨dE₁, hdE₁⟩ := actionTransport_exists_restrictDescent G₁ G₂ hX a₁ a₂ hProd₁ hProd₂ hTriple₁
    hTriple₂ h hh h_proj h_smul h_unit h_faceDrop h_mulWhisker h_actWhisker hbefore_eq hafter_eq E dE
  obtain ⟨dL₁, hdL₁⟩ := actionTransport_exists_restrictDescent G₁ G₂ hX a₁ a₂ hProd₁ hProd₂ hTriple₁
    hTriple₂ h hh h_proj h_smul h_unit h_faceDrop h_mulWhisker h_actWhisker hbefore_eq hafter_eq L dL
  obtain ⟨dB₁, hdB₁⟩ := actionTransport_exists_restrictDescent G₁ G₂ hX a₁ a₂ hProd₁ hProd₂ hTriple₁
    hTriple₂ h hh h_proj h_smul h_unit h_faceDrop h_mulWhisker h_actWhisker hbefore_eq hafter_eq B dB
  have hφ₁ : IsEquivariantDerivedHom hX a₁ dE₁ dB₁ (IdF.map φ) := by
    rw [isEquivariantDerivedHom_iff, hdE₁, hdB₁]
    exact fixedObstructionDescentIso_natural idX h p₂ a₂.smul p₁ a₁.smul before after
      hX hX hProd₂ hProd₁ φ dE.descentIso dB.descentIso ((isEquivariantDerivedHom_iff ..).mp hφ)
  have hr₁ : IsEquivariantDerivedHom hX a₁ dL₁ dB₁ (IdF.map r_mor) := by
    rw [isEquivariantDerivedHom_iff, hdL₁, hdB₁]
    exact fixedObstructionDescentIso_natural idX h p₂ a₂.smul p₁ a₁.smul before after
      hX hX hProd₂ hProd₁ r_mor dL.descentIso dB.descentIso ((isEquivariantDerivedHom_iff ..).mp hr)
  have hs₁ : IdF.map i ≫ IdF.map φ = IdF.map u ≫ IdF.map r_mor := by
    rw [← IdF.map_comp, ← IdF.map_comp, hs]
  -- Pullback along h is an equivalence on both modules and derived categories
  have hHpull_equiv : Hpull.IsEquivalence :=
    dmStackDerivedPullback_isEquivalence_of_inverse h hInv h_hInv hInv_h hProd₂ hProd₁
  have hMod_equiv : (dmModulePullback h hProd₂ hProd₁).IsEquivalence :=
    dmModulePullback_isEquivalence_of_bicategoryEquivalence
      (Bicategory.Equivalence.mkOfAdjointifyCounit (eqc h_hInv.symm) (eqc hInv_h))
      hProd₂ hProd₁
  -- Shared square identities for transporting equivariance across Hpull
  let sqB := dmDerivedPullbackSquareOfTwoCell idX p₁ p₂ h before hX hX hProd₂ hProd₁
  let sqA := dmDerivedPullbackSquareOfTwoCell idX a₁.smul a₂.smul h after hX hX hProd₂ hProd₁
  have hL_eq : ∀ {M₁ M₂ : DerivedCategory.{u + 1} (DifferentialStackModules X)}
      (dM₂ : EquivariantActionGroupoidDescent S G₂.X hX a₂ M₂ hProd₂ inferInstance hTriple₂ inferInstance)
      (dM₂' : EquivariantActionGroupoidDescent S G₁.X hX a₁ (IdF.obj M₂) hProd₁ inferInstance hTriple₁ inferInstance)
      (_hdM₂' : dM₂'.descentIso = fixedObstructionDescentIso idX h p₂ a₂.smul p₁ a₁.smul before after hX hX hProd₂ hProd₁ M₂ dM₂.descentIso)
      (f : M₁ ⟶ M₂),
      P₁.map (IdF.map f) ≫ dM₂'.descentIso.hom =
        sqB.hom.app M₁ ≫ Hpull.map (P₂.map f ≫ dM₂.descentIso.hom) ≫ sqA.inv.app M₂ := by
    intro M₁ M₂ dM₂ dM₂' hdM₂' f
    have hnatB : (IdF ⋙ P₁).map f ≫ sqB.hom.app M₂ = sqB.hom.app M₁ ≫ Hpull.map (P₂.map f) :=
      sqB.hom.naturality f
    rw [hdM₂']
    change (IdF ⋙ P₁).map f ≫ (fixedObstructionDescentIso idX h p₂ a₂.smul p₁ a₁.smul before
      after hX hX hProd₂ hProd₁ M₂ dM₂.descentIso).hom = _
    rw [fixedObstructionDescentIso_def]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Hpull.map_comp, Category.assoc]
    change (IdF ⋙ P₁).map f ≫ sqB.hom.app M₂ ≫ Hpull.map dM₂.descentIso.hom ≫ sqA.inv.app M₂ = _
    rw [← Category.assoc ((IdF ⋙ P₁).map f), hnatB, Category.assoc]
  have hR_eq : ∀ {M₁ M₂ : DerivedCategory.{u + 1} (DifferentialStackModules X)}
      (dM₁ : EquivariantActionGroupoidDescent S G₂.X hX a₂ M₁ hProd₂ inferInstance hTriple₂ inferInstance)
      (dM₁' : EquivariantActionGroupoidDescent S G₁.X hX a₁ (IdF.obj M₁) hProd₁ inferInstance hTriple₁ inferInstance)
      (_hdM₁' : dM₁'.descentIso = fixedObstructionDescentIso idX h p₂ a₂.smul p₁ a₁.smul before after hX hX hProd₂ hProd₁ M₁ dM₁.descentIso)
      (f : M₁ ⟶ M₂),
      dM₁'.descentIso.hom ≫ A₁.map (IdF.map f) =
        sqB.hom.app M₁ ≫ Hpull.map (dM₁.descentIso.hom ≫ A₂.map f) ≫ sqA.inv.app M₂ := by
    intro M₁ M₂ dM₁ dM₁' hdM₁' f
    have hnatA : sqA.inv.app M₁ ≫ (IdF ⋙ A₁).map f = Hpull.map (A₂.map f) ≫ sqA.inv.app M₂ :=
      (sqA.inv.naturality f).symm
    rw [hdM₁']
    change (fixedObstructionDescentIso idX h p₂ a₂.smul p₁ a₁.smul before
      after hX hX hProd₂ hProd₁ M₁ dM₁.descentIso).hom ≫ (IdF ⋙ A₁).map f = _
    rw [fixedObstructionDescentIso_def]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Hpull.map_comp, Category.assoc]
    change sqB.hom.app M₁ ≫ Hpull.map dM₁.descentIso.hom ≫ sqA.inv.app M₁ ≫ (IdF ⋙ A₁).map f = _
    rw [hnatA]
  -- Transfer homology intertwining forward along Hpull
  have hhom_transfer : ∀ {M₁ M₂ : DerivedCategory.{u + 1} (DifferentialStackModules X)}
      (dM₁ : EquivariantActionGroupoidDescent S G₂.X hX a₂ M₁ hProd₂ inferInstance hTriple₂ inferInstance)
      (dM₂ : EquivariantActionGroupoidDescent S G₂.X hX a₂ M₂ hProd₂ inferInstance hTriple₂ inferInstance)
      (dM₁' : EquivariantActionGroupoidDescent S G₁.X hX a₁ (IdF.obj M₁) hProd₁ inferInstance hTriple₁ inferInstance)
      (dM₂' : EquivariantActionGroupoidDescent S G₁.X hX a₁ (IdF.obj M₂) hProd₁ inferInstance hTriple₁ inferInstance)
      (_hdM₁' : dM₁'.descentIso = fixedObstructionDescentIso idX h p₂ a₂.smul p₁ a₁.smul before after hX hX hProd₂ hProd₁ M₁ dM₁.descentIso)
      (_hdM₂' : dM₂'.descentIso = fixedObstructionDescentIso idX h p₂ a₂.smul p₁ a₁.smul before after hX hX hProd₂ hProd₁ M₂ dM₂.descentIso)
      (f : M₁ ⟶ M₂),
      (∀ j : ℤ,
        (DerivedCategory.homologyFunctor (DifferentialStackModules (groupSchemeActionProduct G₂.X ⟨X, toBase⟩).X) j).map
          (P₂.map f ≫ dM₂.descentIso.hom) =
        (DerivedCategory.homologyFunctor (DifferentialStackModules (groupSchemeActionProduct G₂.X ⟨X, toBase⟩).X) j).map
          (dM₁.descentIso.hom ≫ A₂.map f)) →
      ∀ j : ℤ,
        (DerivedCategory.homologyFunctor (DifferentialStackModules (groupSchemeActionProduct G₁.X ⟨X, toBase⟩).X) j).map
          (P₁.map (IdF.map f) ≫ dM₂'.descentIso.hom) =
        (DerivedCategory.homologyFunctor (DifferentialStackModules (groupSchemeActionProduct G₁.X ⟨X, toBase⟩).X) j).map
          (dM₁'.descentIso.hom ≫ A₁.map (IdF.map f)) := by
    intro M₁ M₂ dM₁ dM₂ dM₁' dM₂' hdM₁' hdM₂' f hf j
    let φh := inducedEtaleRingedToposMorphism h hProd₂ hProd₁
    let Fmod := Sheaf.modulePullback
      (structureSheafCommRing (groupSchemeActionProduct G₂.X ⟨X, toBase⟩).X.toSchPseudofunctor)
      (structureSheafCommRing (groupSchemeActionProduct G₁.X ⟨X, toBase⟩).X.toSchPseudofunctor) φh
    have : Fmod.IsEquivalence := by
      dsimp only [Fmod]
      rw [← dmModulePullback_def h hProd₂ hProd₁]
      exact hMod_equiv
    have : PreservesFiniteLimits Fmod :=
      (HodgeAtoms.Stack.functor_additive_preservesFiniteLimits_preservesFiniteColimits_of_isEquivalence
        Fmod).2.1
    have : PreservesFiniteColimits Fmod :=
      (HodgeAtoms.Stack.functor_additive_preservesFiniteLimits_preservesFiniteColimits_of_isEquivalence
        Fmod).2.2
    obtain ⟨ch, _⟩ := HodgeAtoms.Stack.exact_pullback_homology_comparison φh j
    let Hj := DerivedCategory.homologyFunctor
      (DifferentialStackModules (groupSchemeActionProduct G₁.X ⟨X, toBase⟩).X) j
    have hnat : ∀ {U₁ U₂ : DerivedCategory.{u + 1} (DifferentialStackModules (groupSchemeActionProduct G₂.X ⟨X, toBase⟩).X)}
        (w : U₁ ⟶ U₂),
        Hj.map (Hpull.map w) =
          ch.inv.app U₁ ≫ Fmod.map
            ((DerivedCategory.homologyFunctor (DifferentialStackModules (groupSchemeActionProduct G₂.X ⟨X, toBase⟩).X) j).map w) ≫
            ch.hom.app U₂ := by
      intro U₁ U₂ w
      have hn := ch.hom.naturality w
      change Fmod.map
          ((DerivedCategory.homologyFunctor (DifferentialStackModules (groupSchemeActionProduct G₂.X ⟨X, toBase⟩).X) j).map w) ≫
        ch.hom.app U₂ = ch.hom.app U₁ ≫ Hj.map (Hpull.map w) at hn
      rw [hn, Iso.inv_hom_id_app_assoc]
    rw [hL_eq dM₂ dM₂' hdM₂' f, hR_eq dM₁ dM₁' hdM₁' f]
    change Hj.map (sqB.hom.app M₁ ≫ Hpull.map (P₂.map f ≫ dM₂.descentIso.hom) ≫ sqA.inv.app M₂) =
      Hj.map (sqB.hom.app M₁ ≫ Hpull.map (dM₁.descentIso.hom ≫ A₂.map f) ≫ sqA.inv.app M₂)
    rw [Hj.map_comp, Hj.map_comp, Hj.map_comp, Hj.map_comp, hnat, hnat, hf j]
  have hi₁ := hhom_transfer dK dE dK₁ dE₁ hdK₁ hdE₁ i hi
  have hu₁ := hhom_transfer dK dL dK₁ dL₁ hdK₁ hdL₁ u hu
  obtain ⟨i₁', u₁', hcomp₁, hHi₁, hHu₁, heqi₁, hequ₁⟩ :=
    havg₁ (IdF.obj K) (IdF.obj E) (IdF.obj L) (IdF.obj B) dK₁ dE₁ dL₁ dB₁
      (IdF.map i) (IdF.map u) (IdF.map φ) (IdF.map r_mor) hφ₁ hr₁ hs₁ hi₁ hu₁
  let i' : K ⟶ E := ε.inv.app K ≫ i₁' ≫ ε.hom.app E
  let u' : K ⟶ L := ε.inv.app K ≫ u₁' ≫ ε.hom.app L
  have hId_i' : IdF.map i' = i₁' := by
    have hn : IdF.map i' ≫ ε.hom.app E = ε.hom.app K ≫ i' := ε.hom.naturality i'
    calc IdF.map i'
        = IdF.map i' ≫ ε.hom.app E ≫ ε.inv.app E := by rw [Iso.hom_inv_id_app, Category.comp_id]
      _ = (IdF.map i' ≫ ε.hom.app E) ≫ ε.inv.app E := (Category.assoc ..).symm
      _ = (ε.hom.app K ≫ i') ≫ ε.inv.app E := by rw [hn]
      _ = i₁' := by
        dsimp only [i']
        simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app, Category.comp_id]
  have hId_u' : IdF.map u' = u₁' := by
    have hn : IdF.map u' ≫ ε.hom.app L = ε.hom.app K ≫ u' := ε.hom.naturality u'
    calc IdF.map u'
        = IdF.map u' ≫ ε.hom.app L ≫ ε.inv.app L := by rw [Iso.hom_inv_id_app, Category.comp_id]
      _ = (IdF.map u' ≫ ε.hom.app L) ≫ ε.inv.app L := (Category.assoc ..).symm
      _ = (ε.hom.app K ≫ u') ≫ ε.inv.app L := by rw [hn]
      _ = u₁' := by
        dsimp only [u']
        simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app, Category.comp_id]
  have hcomp : i' ≫ φ = u' ≫ r_mor := by
    dsimp only [i', u']
    have hφ_nat : ε.hom.app E ≫ φ = IdF.map φ ≫ ε.hom.app B := (ε.hom.naturality φ).symm
    have hr_nat : ε.hom.app L ≫ r_mor = IdF.map r_mor ≫ ε.hom.app B := (ε.hom.naturality r_mor).symm
    rw [Category.assoc, Category.assoc, hφ_nat, Category.assoc, Category.assoc, hr_nat,
      ← Category.assoc i₁', ← Category.assoc u₁', hcomp₁]
  have hHi : ∀ j : ℤ, (DerivedCategory.homologyFunctor (DifferentialStackModules X) j).map i' =
      (DerivedCategory.homologyFunctor (DifferentialStackModules X) j).map i := by
    intro j
    have hi_eq : i = ε.inv.app K ≫ IdF.map i ≫ ε.hom.app E := by
      have hn : IdF.map i ≫ ε.hom.app E = ε.hom.app K ≫ i := ε.hom.naturality i
      rw [hn, Iso.inv_hom_id_app_assoc]
    conv_rhs => rw [hi_eq]
    dsimp only [i']
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, hHi₁ j]
  have hHu : ∀ j : ℤ, (DerivedCategory.homologyFunctor (DifferentialStackModules X) j).map u' =
      (DerivedCategory.homologyFunctor (DifferentialStackModules X) j).map u := by
    intro j
    have hu_eq : u = ε.inv.app K ≫ IdF.map u ≫ ε.hom.app L := by
      have hn : IdF.map u ≫ ε.hom.app L = ε.hom.app K ≫ u := ε.hom.naturality u
      rw [hn, Iso.inv_hom_id_app_assoc]
    conv_rhs => rw [hu_eq]
    dsimp only [u']
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, hHu₁ j]
  -- Reflect equivariance back along the equivalence Hpull
  have hreflect : ∀ {M₁ M₂ : DerivedCategory.{u + 1} (DifferentialStackModules X)}
      (dM₁ : EquivariantActionGroupoidDescent S G₂.X hX a₂ M₁ hProd₂ inferInstance hTriple₂ inferInstance)
      (dM₂ : EquivariantActionGroupoidDescent S G₂.X hX a₂ M₂ hProd₂ inferInstance hTriple₂ inferInstance)
      (dM₁' : EquivariantActionGroupoidDescent S G₁.X hX a₁ (IdF.obj M₁) hProd₁ inferInstance hTriple₁ inferInstance)
      (dM₂' : EquivariantActionGroupoidDescent S G₁.X hX a₁ (IdF.obj M₂) hProd₁ inferInstance hTriple₁ inferInstance)
      (_hdM₁' : dM₁'.descentIso = fixedObstructionDescentIso idX h p₂ a₂.smul p₁ a₁.smul before after hX hX hProd₂ hProd₁ M₁ dM₁.descentIso)
      (_hdM₂' : dM₂'.descentIso = fixedObstructionDescentIso idX h p₂ a₂.smul p₁ a₁.smul before after hX hX hProd₂ hProd₁ M₂ dM₂.descentIso)
      (f : M₁ ⟶ M₂),
      IsEquivariantDerivedHom hX a₁ dM₁' dM₂' (IdF.map f) →
      IsEquivariantDerivedHom hX a₂ dM₁ dM₂ f := by
    intro M₁ M₂ dM₁ dM₂ dM₁' dM₂' hdM₁' hdM₂' f hf
    rw [isEquivariantDerivedHom_iff] at hf ⊢
    rw [hL_eq dM₂ dM₂' hdM₂' f, hR_eq dM₁ dM₁' hdM₁' f] at hf
    have hf' : Hpull.map (P₂.map f ≫ dM₂.descentIso.hom) =
        Hpull.map (dM₁.descentIso.hom ≫ A₂.map f) :=
      (cancel_mono (sqA.inv.app M₂)).mp ((cancel_epi (sqB.hom.app M₁)).mp hf)
    exact Hpull.map_injective hf'
  exact ⟨i', u', hcomp, hHi, hHu,
    hreflect dK dE dK₁ dE₁ hdK₁ hdE₁ i' (by rw [hId_i']; exact heqi₁),
    hreflect dK dL dK₁ dL₁ hdK₁ hdL₁ u' (by rw [hId_u']; exact hequ₁)⟩

end HodgeAtoms
