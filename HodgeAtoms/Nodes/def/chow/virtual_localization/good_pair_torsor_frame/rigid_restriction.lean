module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq.action_product_hom_ext
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_fst
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_snd
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.derived_restriction
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.definition.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.triple
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.changed_action_cells
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.normalize
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.normalized_cells

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
universe u

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Pseudofunctor.StrongTrans.homCategory smallEtaleHasDerivedCategory

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]
  {F X : StackInGroupoids.{u}} {toBaseF : StackInGroupoids.Hom F (schemeStack S)}
  {toBase : StackInGroupoids.Hom X (schemeStack S)}

variable {H : Over S} [GrpObj H]

/-- Restriction along an action square when the double unit detects equality of cells. -/
theorem exists_restrictedDescent_of_rigid (ρ : G ⟶ H) [IsMonHom ρ]
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (actF : DmStackGroupAction (G := G) F toBaseF) (act : DmStackGroupAction (G := H) X toBase)
    (hDF : IsDeligneMumford (groupSchemeActionProduct G ⟨F, toBaseF⟩).X)
    (hDX : IsDeligneMumford (groupSchemeActionProduct H ⟨X, toBase⟩).X)
    (hTF : IsDeligneMumford (tripDom (G := G) toBaseF))
    (hTX : IsDeligneMumford (tripDom (G := H) toBase))
    (i : StackInGroupoids.Hom F X)
    (h : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨F, toBaseF⟩).X
      (groupSchemeActionProduct H ⟨X, toBase⟩).X)
    (hi : i ≫ₛ toBase = toBaseF)
    (hf : h ≫ₛ actFst (G := H) toBase = actFst (G := G) toBaseF ≫ₛ schemeStackMap ρ.left)
    (hs : h ≫ₛ groupSchemeActionProjectionPseudofunctor H ⟨X, toBase⟩ =
      groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩ ≫ₛ i)
    (θ : Cell((groupSchemeActionProduct G ⟨F, toBaseF⟩).X, X; actF.smul ≫ₛ i, h ≫ₛ act.smul))
    (s : StackInGroupoids.Hom F (tripDom (G := G) toBaseF))
    (s₀ : s ≫ₛ actF.faceDrop = actF.unitMap) (s₁ : s ≫ₛ actF.mulWhisker = actF.unitMap)
    (s₂ : s ≫ₛ actF.assoc ≫ₛ actF.actWhisker = actF.unitMap)
    (inj : ∀ {l r : StackInGroupoids.Hom F (groupSchemeActionProduct H ⟨X, toBase⟩).X}
      (α β : Cell(F, (groupSchemeActionProduct H ⟨X, toBase⟩).X; l, r)),
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α
        (groupSchemeActionProjectionPseudofunctor H ⟨X, toBase⟩) =
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) β
        (groupSchemeActionProjectionPseudofunctor H ⟨X, toBase⟩) → α = β)
    (rigid : ∀ {l r : StackInGroupoids.Hom (tripDom (G := G) toBaseF) X}
      (α β : Cell(tripDom (G := G) toBaseF, X; l, r)),
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) s α =
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) s β → α = β)
    (K : DerivedCategory (DifferentialStackModules X))
    (L : EquivariantActionGroupoidDescent S H hX act K hDX (smallEtaleHasDerivedCategory _)
      hTX (smallEtaleHasDerivedCategory _)) :
    ∃ L' : EquivariantActionGroupoidDescent S G hF actF
        ((dmStackDerivedPullback i hX hF).obj K) hDF (smallEtaleHasDerivedCategory _)
        hTF (smallEtaleHasDerivedCategory _),
      IsRestrictedActionGroupoidIso i (schemeStackMap ρ.left)
        (actFst (G := H) toBase) (actFst (G := G) toBaseF)
        (groupSchemeActionProjectionPseudofunctor H ⟨X, toBase⟩) act.smul
        (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩) actF.smul
        hX hF hDX hDF K L.descentIso L'.descentIso := by
  obtain ⟨hh, yu, y₀, y₁, y₂⟩ := exists_changeGroup_triple ρ i hi actF act h hf hs
  have e : actF.unitMap ≫ₛ actF.smul ≫ₛ i = actF.unitMap ≫ₛ h ≫ₛ act.smul := by
    rw [← strongTrans_vcomp_assoc, actF.one_smul, ← strongTrans_vcomp_assoc, yu,
      strongTrans_vcomp_assoc, act.one_smul]
    exact (Category.id_comp (obj := StackInGroupoids.{u}) i).trans
      (Category.comp_id (obj := StackInGroupoids.{u}) i).symm
  obtain ⟨after, norm⟩ := exists_unit_normalized_cell (B := SchPseudofunctor.{u})
    actF.unitMap actF.smul i actF.one_smul θ (eqc e)
  have st : s ≫ₛ (actF.assoc ≫ₛ actF.actWhisker) ≫ₛ h =
      s ≫ₛ hh ≫ₛ act.assoc ≫ₛ act.actWhisker := by
    apply equivariantLinearization_hbq_action_product_hom_ext (G := H) (X := X) (toBase := toBase)
    · exact (strongTrans_vcomp_assoc _ _ _).trans
        ((congrArg (s ≫ₛ ·) y₂).trans (strongTrans_vcomp_assoc _ _ _).symm)
    · rw [strongTrans_vcomp_assoc s, strongTrans_vcomp_assoc s (hh ≫ₛ _),
        strongTrans_vcomp_assoc hh, ← dmStack_faceDrop_smul,
        ← strongTrans_vcomp_assoc hh, ← y₀, strongTrans_vcomp_assoc actF.faceDrop,
        ← strongTrans_vcomp_assoc s actF.faceDrop, s₀, ← e,
        strongTrans_vcomp_assoc (actF.assoc ≫ₛ actF.actWhisker), ← strongTrans_vcomp_assoc s (actF.assoc ≫ₛ actF.actWhisker), s₂,
        ← strongTrans_vcomp_assoc actF.unitMap actF.smul, actF.one_smul, hs,
        ← strongTrans_vcomp_assoc actF.unitMap, actF.unitMap_snd]
  obtain ⟨c₂, cells⟩ := exists_coherentActionCells_of_unit hs.symm after yu y₀ y₁
    act.unitMap_snd act.one_smul actF.unitMap_snd actF.one_smul
    (act.mulWhisker_snd.trans act.faceDrop_snd.symm) (dmStack_faceDrop_smul act) act.mul_smul.symm
    (actF.mulWhisker_snd.trans actF.faceDrop_snd.symm) (dmStack_faceDrop_smul actF) actF.mul_smul.symm
    (fun c => exists_cell_to_actionProduct hs y₂ c) ⟨e, norm⟩ s s₀ s₁ s₂ st inj rigid
  obtain ⟨L', hL'⟩ := exists_restrictedDerivedDescent hF hX actF act hDF hDX hTF hTX i h hh
    (eqc hs.symm) after (eqc yu) (eqc y₀) (eqc y₁) c₂ cells K L
  exact ⟨L', (isRestrictedActionGroupoidIso_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
    ⟨h, hf, eqc hs.symm, after, hL'⟩⟩

end HodgeAtoms
