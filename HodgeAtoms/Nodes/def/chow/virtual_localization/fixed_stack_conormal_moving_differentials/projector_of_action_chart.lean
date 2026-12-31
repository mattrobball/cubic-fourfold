module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.action_product_chart_lifts
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_maps
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.action_cells
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification.linearization.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.action_section_pairs
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.chart_function_values
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.projector_of_descent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.projector_of_descent_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.projector_of_matches

/-!
# The weight projector on the differential of a semi-invariant function

The torus acts on the restriction to `F` of the differentials of `X` through the action of a chart.
-/

public section

open CategoryTheory Opposite Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

attribute [local instance] CategoryTheory.uliftCategory

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "BaseAct(" G "," F ")" => trivialCoherentAction (yonedaGrp.obj G) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
/-- The scheme of a chart, over the base. -/
local notation "Chart(" W ", " b ")" => Over.mk (schemeChartToBase W b)

/-- If `u * v = 1` and `y = f u * x`, then `x = f v * y`. -/
theorem eq_map_mul_of_eq_map_mul {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) {u v : A}
    (huv : u * v = 1) {x y : B} (h : y = f u * x) : x = f v * y := by
  rw [h, ← mul_assoc, ← map_mul, mul_comm v u, huv, map_one, one_mul]

/-- In a group, `1 = g⁻¹` if and only if `g = 1`, inside a case distinction. -/
theorem ite_one_eq_inv {G A : Type*} [Group G] (g : G) (x y : A) [Decidable ((1 : G) = g⁻¹)]
    [Decidable (g = 1)] : (if (1 : G) = g⁻¹ then x else y) = if g = 1 then x else y := by
  by_cases h : g = 1
  · rw [ite_eq_left h, ite_eq_left (by rw [h, inv_one])]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (inv_eq_one.mp h'.symm))]

/-- The pullback to the source chart of the differential of a function on the target chart. -/
local notation "sec(" i "; " hX ", " hF "; " t "; " c ", " b ")" =>
  dmEvaluateDirectImage i hX hF _ (dmSectionPairPoint i hX hF (RelativeDifferentialChart.square c))
    (((dmModulePullbackAdj i hX hF).unit.app (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism t (schemeStack_isDeligneMumford _) hX).structureMap).1).val.app
        (op (SchemeChartEtaleObjectData.object (RelativeDifferentialChart.target c)))
      ((sheafDifferentialPair
        (inducedEtaleRingedToposMorphism t (schemeStack_isDeligneMumford _) hX).structureMap).2.d
          (dmChartFunction (RelativeDifferentialChart.target c) b)))

open scoped Classical in
/-- Let `W` be a chart of `X` with an action of the split torus compatible with the action on `X`, and
let `b` be a function on `W` on which the torus acts through the character `ψ`. The projector of the
trivial character on the restriction to `F` of the differentials of `X` sends the pullback of `d b` to
itself when `ψ` is trivial and to zero otherwise. -/
theorem weightProjector_of_semiinvariant (r : ℕ) {S : Scheme.{u}} {F X : FppfSliceStack S}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (splitTorusOver S (ULift (Fin r)))) X.val)
    (α : (BaseAct(splitTorusOver S (ULift (Fin r)),F)).action ⟶ A.action)
    (i : StackOver.Hom (OnBase F) (OnBase X))
    (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X.val ≅
      sliceExtensionTotalComparison F.val ⋙ CoGrothendieck.map
        (show F.val ⟶ X.val from (BaseAct(splitTorusOver S (ULift (Fin r)),F)).restrict ▸
          A.restrict ▸ (yonedaGrp.obj (splitTorusOver S (ULift
            (Fin r)))).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget X.val).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F.val).obj z).base) (e.hom.app z))
    (hF : IsDeligneMumford (OnBase F).X) (hX : IsDeligneMumford (OnBase X).X)
    (hsep : dmFiniteTypeProperStacks.IsSeparatedStack (OnBase X))
    (hGF : IsDeligneMumford (groupSchemeActionProduct
      (splitTorusOver S (ULift (Fin r))).X (OnBase F)).X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct
      (splitTorusOver S (ULift (Fin r))).X (OnBase X)).X)
    (hGGF : IsDeligneMumford (tripDom (G := (splitTorusOver S (ULift (Fin r))).X)
      (OnBase F).toBase))
    (cl : DmStackModuleLinearization S (splitTorusOver S (ULift (Fin r))).X hF
      (trivialDmStackGroupAction (splitTorusOver S (ULift (Fin r))) F) hGF hGGF
      (dmConormalModule i.left hX hF))
    (dl : DmStackModuleLinearization S (splitTorusOver S (ULift (Fin r))).X hF
      (trivialDmStackGroupAction (splitTorusOver S (ULift (Fin r))) F) hGF hGGF
      ((dmModulePullback i.left hX hF).obj (dmBaseDifferentials hX (OnBase X).toBase)))
    (hLin : IsCoherentFixedConormalLinearization A α i e vertical hF hX hGF hGX hGGF
      { conormal := dmConormalModule i.left hX hF
        differentials := (dmModulePullback i.left hX hF).obj
          (dmBaseDifferentials hX (OnBase X).toBase)
        differential := dmConormalDifferential hF hX (schemeStack_isDeligneMumford S)
          i.left (OnBase X).toBase
        conormalLinearization := cl
        differentialsLinearization := dl })
    (qc : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (OnBase F).X.toSchPseudofunctor))
      ((dmModulePullback i.left hX hF).obj (dmBaseDifferentials hX (OnBase X).toBase)))
    (c : RelativeDifferentialChart (f := i.left) (hX := hF) (hY := hX)) (hAff : IsAffine c.target.U)
    (M : ModObj (splitTorusOver S (ULift (Fin r))).X Chart(c.target, (OnBase X).toBase))
    (θ : Cell(schemeStack ((splitTorusOver S (ULift (Fin r))).X ⊗
        Chart(c.target, (OnBase X).toBase)).left, (OnBase X).X;
      (ofPresheafHom (yoneda.map (γ[(splitTorusOver S (ULift (Fin r))).X,
        Chart(c.target, (OnBase X).toBase)]).left)).vcomp c.target.toX,
      (actionProductLiftOfSchemes (splitTorusOver S (ULift (Fin r))) c.target
        (fst (splitTorusOver S (ULift (Fin r))).X Chart(c.target, (OnBase X).toBase)).left
        (snd (splitTorusOver S (ULift (Fin r))).X Chart(c.target, (OnBase X).toBase)).left
        ((Over.w _).trans (Over.w _).symm)).vcomp (coherentActionMorphism A).left))
    (b : Γ(c.target.U, ⊤)) (ψ : TauCeti.SplitTorus.characterGroup (Fin r))
    (hb : (Scheme.Γ.map (γ[(splitTorusOver S (ULift (Fin r))).X,
          Chart(c.target, (OnBase X).toBase)]).left.op) b =
      (Scheme.Γ.map (fst (splitTorusOver S (ULift (Fin r))).X
          Chart(c.target, (OnBase X).toBase)).left.op) (splitTorusMonomial S ψ) *
        (Scheme.Γ.map (snd (splitTorusOver S (ULift (Fin r))).X
          Chart(c.target, (OnBase X).toBase)).left.op) b) :
    (moduleWeightProjector r F hF _ qc dl 1).val.app (op c.source.object)
        sec(i.left; hX, hF; (OnBase X).toBase; c, b) =
      if ψ = 1 then sec(i.left; hX, hF; (OnBase X).toBase; c, b) else 0 := by
  let G := splitTorusOver S (ULift.{u} (Fin r))
  let prF := groupSchemeActionProjectionPseudofunctor G.X (OnBase F)
  let prX := groupSchemeActionProjectionPseudofunctor G.X (OnBase X)
  let j := (groupSchemeActionProductMap G.X i).left
  let act := (coherentActionMorphism A).left
  let fix : Cell((groupSchemeActionProduct G.X (OnBase F)).X, (OnBase X).X; prF.vcomp i.left,
      j.vcomp act) :=
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (trivialCoherentActionUnitCell G F)
      i.left ≪≫ coherentActionMorphismCell (BaseAct(G,F)) A α i e vertical
  have hG : IsSplitTorusOver G := ⟨ULift.{u} (Fin r), inferInstance, ⟨Iso.refl _⟩⟩
  let incl : Chart(c.source, (OnBase F).toBase) ⟶ Chart(c.target, (OnBase X).toBase) :=
    Over.homMk c.schemeMap (chartSchemeMap_comp_toBase i.w c)
  have hLin' := (IsCoherentFixedConormalLinearization_def A α i e vertical hF hX hGF hGX hGGF
    _).mp hLin
  refine Exists.elim hLin' fun _ h1 => ?_
  refine Exists.elim h1 fun _ h2 => ?_
  refine Exists.elim h2.2 fun p h3 => ?_
  refine Exists.elim h3 fun a h4 => ?_
  have hp := h4.1
  have ha := h4.2.1
  have hD := h4.2.2
  refine Exists.elim (exists_action_cells G A α i e vertical fix rfl).1 fun ηa hunit => ?_
  have h5 := (exists_action_sectionPairs hG i hF hX hsep hGF hGX act
    fix ηa hunit c hAff M θ incl rfl).2
  refine Exists.elim h5 fun QF h => ?_
  refine Exists.elim h fun QX h => ?_
  refine Exists.elim h fun eF h => ?_
  refine Exists.elim h fun eX h => ?_
  refine Exists.elim h fun τ h => ?_
  refine Exists.elim h fun σ₁ h => ?_
  refine Exists.elim h fun σ₂ h => ?_
  refine Exists.elim h fun τ' h => ?_
  have hτ := h.1
  refine Nonempty.elim h.2.1 fun cellX => ?_
  refine Nonempty.elim h.2.2.1 fun cellF => ?_
  have hσ₁ := h.2.2.2.1
  have hσ₂ := h.2.2.2.2.1
  have hτ' := h.2.2.2.2.2.1
  have H₁ := h.2.2.2.2.2.2.1
  have H₂ := h.2.2.2.2.2.2.2
  let WX : SchemeChartEtaleObjectData (groupSchemeActionProduct G.X (OnBase X)).X.toSchPseudofunctor :=
    ⟨QX, _, eX⟩
  let WF : SchemeChartEtaleObjectData (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor :=
    ⟨QF, _, eF⟩
  have hfst : (G.X ◁ incl).left ≫ (fst G.X Chart(c.target, (OnBase X).toBase)).left =
      (fst G.X Chart(c.source, (OnBase F).toBase)).left :=
    congrArg CommaMorphism.left (whiskerLeft_fst G.X incl)
  let ψ' : TauCeti.SplitTorus.characterGroup (Fin r) := ψ⁻¹
  have hb' : (snd G.X Chart(c.target, (OnBase X).toBase)).left.appTop b =
      (fst G.X Chart(c.target, (OnBase X).toBase)).left.appTop (splitTorusMonomial S ψ') *
        (γ[G.X, Chart(c.target, (OnBase X).toBase)]).left.appTop b :=
    eq_map_mul_of_eq_map_mul (fst G.X Chart(c.target, (OnBase X).toBase)).left.appTop.hom
      (splitTorusMonomial_mul_neg S ψ) hb
  have hm := (splitTorusMonomialMultiplication_app_one (OnBase F) ψ' WF
    (fst G.X Chart(c.source, (OnBase F).toBase)).left cellF).trans
      (congrArg (fun k => dmChartFunction WF (k.appTop (splitTorusMonomial S ψ'))) hfst.symm)
  have hw := moduleWeightProjector_of_heq r F hF hGF hGGF
    ((dmModulePullback i.left hX hF).obj (dmBaseDifferentials hX (OnBase X).toBase)) qc dl
    (fixedModuleDescentIso i.left j prX act prF prF (actionProductProjectionCell G i) fix hX hF hGX
      hGF (dmBaseDifferentials hX (OnBase X).toBase) (p ≪≫ a.symm)) hD 1
  have key := weightProjectorOfMatches_descentIso_chartFunction
    (F := (OnBase F).X) (X := (OnBase X).X) (S := schemeStack S)
    (F' := (groupSchemeActionProduct G.X (OnBase F)).X)
    (X' := (groupSchemeActionProduct G.X (OnBase X)).X) (T := G.X.left)
    r hF hX (schemeStack_isDeligneMumford S)
    hGF hGX i.left prX act prF j (OnBase X).toBase (actFst (G := G.X) (OnBase X).toBase)
    (actionProductProjectionCell G i) fix p a hp ha c.target c.source.object WX WF
    c.square τ hτ σ₁ σ₂ τ' H₁ H₂ (snd G.X Chart(c.target, (OnBase X).toBase)).left
    (γ[G.X, Chart(c.target, (OnBase X).toBase)]).left (G.X ◁ incl).left
    (fst G.X Chart(c.target, (OnBase X).toBase)).left hσ₁ hσ₂ hτ' cellX b
    (splitTorusMonomial S ψ') hb' (fun χ => splitTorusMonomialMultiplication (OnBase F) χ) ψ' 1 hm
    (splitTorusProjectionFormula r (OnBase F) hF) qc
    (splitTorusProjectionFormula_matches r (OnBase F) hF)
  exact (congrArg (fun q => q.val.app (op c.source.object)
    sec(i.left; hX, hF; (OnBase X).toBase; c, b)) hw).trans
    (key.trans (ite_one_eq_inv ψ _ _))

end HodgeAtoms
