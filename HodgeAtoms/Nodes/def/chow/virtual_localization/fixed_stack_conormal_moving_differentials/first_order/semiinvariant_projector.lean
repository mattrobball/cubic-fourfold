module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.action_product_chart_lifts
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_maps
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.action_cells
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification.linearization.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.projector_of_descent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.projector_of_descent_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.groupoid_projector

/-!
# The weight projector on a function which is semi-invariant on the first-order neighbourhood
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
/-- The split torus of rank `r` over `R`. -/
local notation "Tor(" R ", " r ")" => splitTorusOver (Spec (CommRingCat.of R)) (ULift (Fin r))
/-- The scheme of a chart, over the base. -/
local notation "Chart(" W ", " b ")" => Over.mk (schemeChartToBase W b)
/-- The map of stacks given by a map of schemes over the base. -/
local notation "sch(" f ")" => ofPresheafHom (yoneda.map (CommaMorphism.left f))
/-- The map from `G ×_S W` to `G ×_S X`. -/
local notation "GLift(" G ", " X ", " W ")" =>
  actionProductLiftOfSchemes G W (fst (Grp.X G) Chart(W, StackOver.toBase (OnBase X))).left
    (snd (Grp.X G) Chart(W, StackOver.toBase (OnBase X))).left ((Over.w _).trans (Over.w _).symm)
local notation "GProd(" G ", " Y ")" => StackOver.X (groupSchemeActionProduct (Grp.X G) (OnBase Y))
/-- The unit section of `G ×_S V`. -/
local notation "unitSec(" G "," V ")" => (λ_ V).inv ≫ η[Grp.X G] ▷ V
/-- The global functions vanishing on a closed subscheme of an affine scheme. -/
local notation "van(" j ")" =>
  (Scheme.Hom.ker j).ideal ⟨⊤, isAffineOpen_top _⟩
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
/-- Let `P₁` be the first-order neighbourhood of `F` in a chart `P` of `X`, with an action of the split
torus which lifts to the scheme `V` of isomorphisms between points of `P` and their translates. Let `b`
be a function on `P` on whose restriction to `P₁` the torus acts through the character `ψ`. The
projector of the trivial character on the restriction to `F` of the differentials of `X` sends the
pullback of `d b` to itself when `ψ` is trivial and to zero otherwise. -/
theorem weightProjector_of_firstOrder_semiinvariant {k : Type u} [Field k] {r : ℕ}
    {F X : FppfSliceStack (Spec (CommRingCat.of k))}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj Tor(k, r)) X.val)
    (α : (BaseAct(Tor(k, r),F)).action ⟶ A.action)
    (i : StackOver.Hom (OnBase F) (OnBase X))
    (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X.val ≅
      sliceExtensionTotalComparison F.val ⋙ CoGrothendieck.map
        (show F.val ⟶ X.val from (BaseAct(Tor(k, r),F)).restrict ▸ A.restrict ▸
          (yonedaGrp.obj Tor(k, r)).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget X.val).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F.val).obj z).base) (e.hom.app z))
    (hF : IsDeligneMumford (OnBase F).X) (hX : IsDeligneMumford (OnBase X).X)
    (hsep : dmFiniteTypeProperStacks.IsSeparatedStack (OnBase X))
    (hGF : IsDeligneMumford GProd(Tor(k, r), F)) (hGX : IsDeligneMumford GProd(Tor(k, r), X))
    (hGGF : IsDeligneMumford (tripDom (G := Tor(k, r).X) (OnBase F).toBase))
    (cl : DmStackModuleLinearization (Spec (CommRingCat.of k)) Tor(k, r).X hF
      (trivialDmStackGroupAction Tor(k, r) F) hGF hGGF (dmConormalModule i.left hX hF))
    (dl : DmStackModuleLinearization (Spec (CommRingCat.of k)) Tor(k, r).X hF
      (trivialDmStackGroupAction Tor(k, r) F) hGF hGGF
      ((dmModulePullback i.left hX hF).obj (dmBaseDifferentials hX (OnBase X).toBase)))
    (hLin : IsCoherentFixedConormalLinearization A α i e vertical hF hX hGF hGX hGGF
      { conormal := dmConormalModule i.left hX hF
        differentials := (dmModulePullback i.left hX hF).obj
          (dmBaseDifferentials hX (OnBase X).toBase)
        differential := dmConormalDifferential hF hX (schemeStack_isDeligneMumford _)
          i.left (OnBase X).toBase
        conormalLinearization := cl
        differentialsLinearization := dl })
    (qc : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (OnBase F).X.toSchPseudofunctor))
      ((dmModulePullback i.left hX hF).obj (dmBaseDifferentials hX (OnBase X).toBase)))
    (c : RelativeDifferentialChart (f := i.left) (hX := hF) (hY := hX)) (hAff : IsAffine c.target.U)
    (incl : Chart(c.source, (OnBase F).toBase) ⟶ Chart(c.target, (OnBase X).toBase))
    (hincl : incl.left = c.schemeMap) [IsClosedImmersion incl.left]
    {V : Over (Spec (CommRingCat.of k))} [IsAffine V.left]
    (m : V ⟶ Tor(k, r).X ⊗ Chart(c.target, (OnBase X).toBase)) [Etale m.left]
    (n : V ⟶ Chart(c.target, (OnBase X).toBase))
    (θ : Cell(schemeStack V.left, (OnBase X).X; sch(n).vcomp c.target.toX,
      sch(m).vcomp (GLift(Tor(k, r), X, c.target).vcomp (coherentActionMorphism A).left)))
    (u : Chart(c.target, (OnBase X).toBase) ⟶ V)
    (hu₁ : u ≫ m = unitSec(Tor(k, r), Chart(c.target, (OnBase X).toBase))) (hu₂ : u ≫ n = 𝟙 _)
    {P₁ : Over (Spec (CommRingCat.of k))} (κ : P₁ ⟶ Chart(c.target, (OnBase X).toBase))
    [IsClosedImmersion κ.left] (hι : (κ.left.ker).ideal ⟨⊤, @isAffineOpen_top _ hAff⟩ =
      (incl.left.ker).ideal ⟨⊤, @isAffineOpen_top _ hAff⟩ ^ 2)
    [ModObj Tor(k, r).X P₁] (j : Chart(c.source, (OnBase F).toBase) ⟶ P₁) (hj : j ≫ κ = incl)
    (hfix : (Tor(k, r).X ◁ j) ≫ γ[Tor(k, r).X, P₁] = snd _ _ ≫ j)
    (s : Tor(k, r).X ⊗ P₁ ⟶ V) (hs₁ : s ≫ m = Tor(k, r).X ◁ κ) (hs₂ : s ≫ n = γ[Tor(k, r).X, P₁] ≫ κ)
    (hs₃ : incl ≫ u = unitSec(Tor(k, r), Chart(c.source, (OnBase F).toBase)) ≫ (Tor(k, r).X ◁ j) ≫ s)
    (b : Γ(c.target.U, ⊤)) (ψ : TauCeti.SplitTorus.characterGroup (Fin r))
    (hb : (γ[Tor(k, r).X, P₁]).left.appTop (κ.left.appTop b) =
        (fst Tor(k, r).X P₁).left.appTop (splitTorusMonomial (Spec (CommRingCat.of k)) ψ) *
          (snd Tor(k, r).X P₁).left.appTop (κ.left.appTop b)) :
    (moduleWeightProjector r F hF _ qc dl 1).val.app (op c.source.object)
        sec(i.left; hX, hF; (OnBase X).toBase; c, b) =
      if ψ = 1 then sec(i.left; hX, hF; (OnBase X).toBase; c, b) else 0 := by
  let fix : Cell(GProd(Tor(k, r), F), (OnBase X).X;
      (groupSchemeActionProjectionPseudofunctor Tor(k, r).X (OnBase F)).vcomp i.left,
      (groupSchemeActionProductMap Tor(k, r).X i).left.vcomp (coherentActionMorphism A).left) :=
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (trivialCoherentActionUnitCell Tor(k, r) F)
      i.left ≪≫ coherentActionMorphismCell (BaseAct(Tor(k, r),F)) A α i e vertical
  have hLin' := (IsCoherentFixedConormalLinearization_def A α i e vertical hF hX hGF hGX hGGF
    _).mp hLin
  refine Exists.elim hLin' fun _ h1 => ?_
  refine Exists.elim h1 fun _ h2 => ?_
  refine Exists.elim h2.2 fun p h3 => ?_
  refine Exists.elim h3 fun a h4 => ?_
  refine Exists.elim (exists_action_cells Tor(k, r) A α i e vertical fix rfl).1 fun ηa hunit => ?_
  have hD' := moduleWeightProjector_of_heq r F hF hGF hGGF
    ((dmModulePullback i.left hX hF).obj (dmBaseDifferentials hX (OnBase X).toBase)) qc dl
    (fixedModuleDescentIso i.left (groupSchemeActionProductMap Tor(k, r).X i).left
      (groupSchemeActionProjectionPseudofunctor Tor(k, r).X (OnBase X)) (coherentActionMorphism A).left
      (groupSchemeActionProjectionPseudofunctor Tor(k, r).X (OnBase F))
      (groupSchemeActionProjectionPseudofunctor Tor(k, r).X (OnBase F))
      (actionProductProjectionCell Tor(k, r) i) fix hX hF hGX
      hGF (dmBaseDifferentials hX (OnBase X).toBase) (p ≪≫ a.symm)) h4.2.2 1
  exact (congrArg (fun q => q.val.app (op c.source.object)
    sec(i.left; hX, hF; (OnBase X).toBase; c, b)) hD').trans
    (descentProjector_of_firstOrder_semiinvariant i hF hX hsep hGF hGX (coherentActionMorphism A).left fix
      ηa hunit p a h4.1 h4.2.1 qc c hAff incl hincl m n θ u hu₁ hu₂ κ hι j hj hfix s hs₁ hs₂ hs₃ b ψ hb)

end HodgeAtoms
