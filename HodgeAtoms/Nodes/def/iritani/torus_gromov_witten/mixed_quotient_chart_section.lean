module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.Concepts.torsor_total_projection
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.mixed_quotient_chart_rho
import HodgeAtoms.Nodes.Concepts.torsor_total_space_cartesian_square
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms

/-- Abstract construction of a natural splitting `sectionMap` of `torsorTotalProjection G` along a
functor `R' : C ⥤ H.CoGrothendieck` equipped with a constant torsor morphism `ρ' : R' ⟶ const t`
whose base map factors through `π : U ⟶ B` via a compatible family `uBase`. -/
private theorem exists_torsorSectionGen {S₀ : Scheme.{0}} (G : Grp (Over S₀))
    [IsAffineHom G.X.hom]
    (t : (quotientSlice G.X (Over.mk (𝟙 S₀))).CoGrothendieck)
    {C : Type*} [Category C]
    (R' : C ⥤ (quotientSlice G.X (Over.mk (𝟙 S₀))).CoGrothendieck)
    (baseF : C ⥤ Scheme.{0})
    (χ : R' ⋙ totalProj (quotientSlice G.X (Over.mk (𝟙 S₀))) ≅ baseF)
    (ρ' : R' ⟶ (Functor.const C).obj t)
    (uBase : ∀ x : C, baseF.obj x ⟶ t.fiber.E.left)
    (hρ_base : ∀ x : C, (ρ'.app x).base.left = χ.hom.app x ≫ uBase x ≫ t.fiber.π.left)
    (hu_nat : ∀ {x₁ x₂ : C} (α : x₁ ⟶ x₂), baseF.map α ≫ uBase x₂ = uBase x₁) :
    let H := quotientSlice G.X (Over.mk (𝟙 S₀))
    let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S₀) G.X
    ∃ sectionMap : R' ⋙ Pseudofunctor.CoGrothendieck.forget H ⟶ R' ⋙ E,
      sectionMap ≫ Functor.whiskerLeft R' (torsorTotalProjection G) = 𝟙 _ ∧
      ∀ x, (sectionMap.app x ≫ E.map (ρ'.app x)).left = χ.hom.app x ≫ uBase x := by
  intro H E
  have hsec_data : ∀ x : C,
      let rObj := R'.obj x
      ∃! s : rObj.base ⟶ E.obj rObj,
        s ≫ rObj.fiber.π = 𝟙 rObj.base ∧
        (s ≫ E.map (ρ'.app x)).left = χ.hom.app x ≫ uBase x := by
    intro x rObj
    have hsq := torsorTotalSpaceCartesianSquare G (ρ'.app x)
    have hu_w : (χ.hom.app x ≫ uBase x) ≫ t.fiber.E.hom = rObj.base.hom := by
      rw [Category.assoc, ← t.fiber.π.w, ← Category.assoc (uBase x), ← Category.assoc (χ.hom.app x),
        ← hρ_base x]
      exact (ρ'.app x).base.w
    let uX : rObj.base ⟶ t.fiber.E := Over.homMk (χ.hom.app x ≫ uBase x) hu_w
    have hcomm : uX ≫ t.fiber.π = 𝟙 rObj.base ≫ (ρ'.app x).base := by
      apply Over.OverMorphism.ext
      rw [Category.id_comp, hρ_base x]
      exact Category.assoc _ _ _
    let s : rObj.base ⟶ E.obj rObj := hsq.lift uX (𝟙 rObj.base) hcomm
    refine ⟨s, ⟨hsq.lift_snd _ _ _, congrArg CommaMorphism.left (hsq.lift_fst _ _ _)⟩, ?_⟩
    intro s' ⟨hs'π, hs'u⟩
    exact hsq.hom_ext
      ((Over.OverMorphism.ext hs'u).trans (hsq.lift_fst uX (𝟙 rObj.base) hcomm).symm)
      (hs'π.trans (hsq.lift_snd uX (𝟙 rObj.base) hcomm).symm)
  let secApp : ∀ x : C, (R'.obj x).base ⟶ E.obj (R'.obj x) :=
    fun x => Classical.choose (hsec_data x)
  have hsecApp_spec : ∀ x,
      secApp x ≫ (R'.obj x).fiber.π = 𝟙 (R'.obj x).base ∧
      (secApp x ≫ E.map (ρ'.app x)).left = χ.hom.app x ≫ uBase x :=
    fun x => (Classical.choose_spec (hsec_data x)).1
  let sectionMap : R' ⋙ Pseudofunctor.CoGrothendieck.forget H ⟶ R' ⋙ E :=
    { app := secApp
      naturality := fun {x₁ x₂} α => by
        have hsq := torsorTotalSpaceCartesianSquare G (ρ'.app x₂)
        refine hsq.hom_ext ?_ ?_
        · have hnatρ : E.map (R'.map α) ≫ E.map (ρ'.app x₂) = E.map (ρ'.app x₁) := by
            rw [← Functor.map_comp]
            exact congrArg E.map ((ρ'.naturality α).trans (Category.comp_id _))
          have hnatχ : (R'.map α).base.left ≫ χ.hom.app x₂ = χ.hom.app x₁ ≫ baseF.map α :=
            χ.hom.naturality α
          apply Over.OverMorphism.ext
          have hL1 : ((R'.map α).base ≫ secApp x₂).left ≫ (E.map (ρ'.app x₂)).left =
              (R'.map α).base.left ≫ χ.hom.app x₂ ≫ uBase x₂ :=
            (congrArg (· ≫ (E.map (ρ'.app x₂)).left) (Over.comp_left _ _)).trans
              ((Category.assoc _ _ _).trans
                ((congrArg ((R'.map α).base.left ≫ ·) (Over.comp_left _ _).symm).trans
                  (congrArg ((R'.map α).base.left ≫ ·) (hsecApp_spec x₂).2)))
          have hL2 : (R'.map α).base.left ≫ χ.hom.app x₂ ≫ uBase x₂ =
              χ.hom.app x₁ ≫ uBase x₁ :=
            (Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ uBase x₂) hnatχ).trans
                ((Category.assoc _ _ _).trans
                  (congrArg (χ.hom.app x₁ ≫ ·) (hu_nat α))))
          have hL3 : (secApp x₁ ≫ E.map (ρ'.app x₁)).left =
              (secApp x₁ ≫ E.map (R'.map α)).left ≫ (E.map (ρ'.app x₂)).left :=
            (congrArg (fun f => (secApp x₁ ≫ f).left) hnatρ.symm).trans
              ((congrArg CommaMorphism.left (Category.assoc _ _ _).symm).trans
                (Over.comp_left _ _))
          exact hL1.trans (hL2.trans ((hsecApp_spec x₁).2.symm.trans hL3))
        · have hπnat : E.map (R'.map α) ≫ (R'.obj x₂).fiber.π =
              (R'.obj x₁).fiber.π ≫ (R'.map α).base :=
            (torsorTotalSpaceCartesianSquare G (R'.map α)).w
          calc ((R'.map α).base ≫ secApp x₂) ≫ (R'.obj x₂).fiber.π
              = (R'.map α).base ≫ secApp x₂ ≫ (R'.obj x₂).fiber.π := Category.assoc _ _ _
            _ = (R'.map α).base ≫ 𝟙 (R'.obj x₂).base :=
                congrArg ((R'.map α).base ≫ ·) (hsecApp_spec x₂).1
            _ = (R'.map α).base := Category.comp_id _
            _ = 𝟙 (R'.obj x₁).base ≫ (R'.map α).base := (Category.id_comp _).symm
            _ = (secApp x₁ ≫ (R'.obj x₁).fiber.π) ≫ (R'.map α).base :=
                congrArg (· ≫ (R'.map α).base) (hsecApp_spec x₁).1.symm
            _ = secApp x₁ ≫ (R'.obj x₁).fiber.π ≫ (R'.map α).base := Category.assoc _ _ _
            _ = secApp x₁ ≫ E.map (R'.map α) ≫ (R'.obj x₂).fiber.π :=
                congrArg (secApp x₁ ≫ ·) hπnat.symm
            _ = (secApp x₁ ≫ E.map (R'.map α)) ≫ (R'.obj x₂).fiber.π :=
                (Category.assoc _ _ _).symm }
  refine ⟨sectionMap, ?_, fun x => (hsecApp_spec x).2⟩
  exact NatTrans.ext (funext fun x => (hsecApp_spec x).1)

attribute [local irreducible] stackActionQuotientSlicePresentation stackActionQuotientForget
set_option cleanup.letToHave false

variable {k : Type} [Field k]
local notation "S" => Spec (CommRingCat.of k)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- Construction of the splitting `sectionMap` on `a.principalCover q` compatible with
`mixedChartRho`. -/
theorem exists_mixedChartSection {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (F : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (GTor(r))) F.val) :
    let G := GTor(r)
    let P := stackActionQuotientSlicePresentation G F A
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let q := stackActionQuotientForget G F A
    let cF := map (a.toQuotient q).left
    let zF := map (a.principalProjection q).left
    let W := cF ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    let χ := Functor.isoWhiskerLeft (zF ⋙ cF) (actionQuotientUnderlyingTestMarking G F A).val
    ∃ sectionMap : (zF ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget H ⟶ (zF ⋙ R) ⋙ E,
      sectionMap ≫ Functor.whiskerLeft (zF ⋙ R) (torsorTotalProjection G) = 𝟙 _ ∧
      ∀ x, (sectionMap.app x ≫ E.map ((mixedChartRho a F A).app (zF.obj x))).left =
        χ.hom.app x ≫ x.fiber.snd.down.as := by
  intro G P H q cF zF W R E χ
  let B := a.pair.quotient
  let U := a.pair.torsorObject.E
  let π := a.pair.torsorObject.π
  let ρChart := mixedChartRho a F A
  have hρ_base_left := (mixedChartRho_isHomLift a F A).2
  let ρ' : zF ⋙ R ⟶ (Functor.const _).obj
      (⟨B, a.pair.torsorObject⟩ : H.CoGrothendieck) :=
    Functor.whiskerLeft zF ρChart
  exact exists_torsorSectionGen G (⟨B, a.pair.torsorObject⟩ : H.CoGrothendieck) (zF ⋙ R)
    ((zF ⋙ cF) ⋙ Pseudofunctor.CoGrothendieck.forget (sliceExtension P.1))
    χ ρ'
    (fun x => x.fiber.snd.down.as)
    (fun x => by
      have hx_hom : (zF.obj x).fiber.snd.down.as =
          (show x.base ⟶ U.left from x.fiber.snd.down.as) ≫ π.left :=
        hom_eq (yoneda.obj B.left) x.fiber.iso.hom
      exact (hρ_base_left (zF.obj x)).trans (congrArg (χ.hom.app x ≫ ·) hx_hom))
    (fun {x₁ x₂} α => (hom_eq (yoneda.obj U.left) α.fiber.snd).symm)

end HodgeAtoms
