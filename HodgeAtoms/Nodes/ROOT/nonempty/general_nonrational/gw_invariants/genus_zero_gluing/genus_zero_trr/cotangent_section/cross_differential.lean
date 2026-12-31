module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.stack_function
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.function_differential
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.cross_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.cross_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.cross_neighbourhood
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.chart_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.intro.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}
open TauCeti.SheafOfModules (ringCatSheaf)
local notation "dm" => schemeStack_isDeligneMumford
set_option quotPrecheck false
local notation "top(" a "," T ")" =>
  Prefunctor.obj (Functor.toPrefunctor (CoGrothendieck.map a)) (CoGrothendieck.mk T
    (⟨⟨𝟙 T⟩⟩ : (StackInGroupoids.toSchPseudofunctor (schemeStack T)).obj ⟨op T⟩))
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "sm" => schemeStackMap
local notation "P(" W "," x ")" => stableMapPointedFamily ((CoGrothendieck.map
  (StableMapMarkedCotangentPresentation.π W)).obj x)

/-- Differentiating the cross ratio gives a cotangent section whose
vanishing on any global pole chart is detected by the pole value. -/
theorem exists_crossDifferential {hM : IsDeligneMumford M(Y,n,β).X}
    (W : StableMapMarkedCotangentPresentation Y n β hM)
    {i j k : Fin n} (hij : j ≠ i) (hk : k ≠ i) :
    ∃ f : SheafOfModules.unit (ringCatSheaf (structureSheafCommRing M(Y,n,β).X.toSchPseudofunctor)) ⟶
        stackSectionCotangentModule hM W.hU W.π (W.σ i),
      ∀ (V : Scheme.{0}) (q : StackInGroupoids.Hom (schemeStack V) M(Y,n,β).X)
        (F : NormalPole (stableMapPointedFamily (Y := Y) (β := β) top(q,V)) i j ⊤),
        (dmModulePullback q hM (dm V)).map f = 0 ↔ F.at hk = 0 := by
  obtain ⟨A,hmark,hnat,hm⟩ := exists_stackCrossFunction W hij hk
  let O := fun x : CoGrothendieck W.U.toSchPseudofunctor =>
    (A.point x).1 ⁻¹ᵁ crossDomain P(W,x) i j
  let w := fun (x : CoGrothendieck W.U.toSchPseudofunctor) (h : O x = ⊤) =>
    ((A.point x).1.appLE (crossDomain P(W,x) i j) ⊤ h.ge).hom
      (crossFunction P(W,x) (stableMapPointedFamily_genusZero _) hij hk)
  let s := M(Y,n,β).toBase
  have inv (T : Scheme.{0}) (x y : W.U.toSchPseudofunctor.obj ⟨op T⟩) (a : x ⟶ y) :
      O ⟨T,x⟩ = O ⟨T,y⟩ ∧ ∀ hx hy, w ⟨T,x⟩ hx = w ⟨T,y⟩ hy :=
    hnat _ _ ((CoGrothendieck.ι _ T).map a)
  have nat (T V : Scheme.{0}) (g : V ⟶ T) (x : W.U.toSchPseudofunctor.obj ⟨op T⟩) :=
    hnat (CoGrothendieck.mk V ((W.U.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x))
      (CoGrothendieck.mk T x) ⟨g,𝟙 _⟩
  obtain ⟨f,hf⟩ := exists_differential_of_natural_function hM W.hU s W.π (W.σ i)
    (fun T x => O ⟨T,x⟩) (fun T x => w ⟨T,x⟩) hmark inv (fun T V g x => ⟨(nat T V g x).1, fun hx hy => (nat T V g x).2 hy hx⟩)
  refine ⟨f, ?_⟩
  intro V q F
  let z := top(q,V)
  let P := stableMapPointedFamily (Y := Y) (β := β) z
  obtain ⟨c⟩ := W.section_comp_proj_iso i
  let θ : z.fiber ≅ (W.π.app ⟨op V⟩).toFunctor.obj (((W.σ i).app ⟨op V⟩).toFunctor.obj z.fiber) :=
    { hom := (c.inv.as.app ⟨op V⟩).toNatTrans.app z.fiber
      inv := (c.hom.as.app ⟨op V⟩).toNatTrans.app z.fiber
      hom_inv_id := congrArg (fun a => (a.as.app ⟨op V⟩).toNatTrans.app z.fiber) c.inv_hom_id
      inv_hom_id := congrArg (fun a => (a.as.app ⟨op V⟩).toNatTrans.app z.fiber) c.hom_inv_id }
  obtain ⟨v,sq,⟨et⟩,pt⟩ := exists_crossChart (Q := M(Y,n,β).X) (U := W.U) A q (W.σ i)
    (P.marking i) (P.marking_comp_toBase i) ((CoGrothendieck.ι _ V).map θ.hom) rfl (hm V z.fiber θ)
  have hg := stableMapPointedFamily_genusZero z
  obtain ⟨N,b,hb,σ,u,ht,hσ,hu,hw⟩ := exists_cross_neighbourhood hg hij hk F
  obtain ⟨l,_,hl⟩ := pt N b
  obtain ⟨ho,he⟩ := crossFunction_point (P := P) (P' := stableMapPointedFamily _)
    (stableMapCurve_isPullback l) (fun m => stableMapCurveMark_natural m l)
    hg (stableMapPointedFamily_genusZero _) hij hk _ b hl ht
  obtain ⟨r,⟨er⟩⟩ := exists_schemeStackMap_iso (S := S₀) (U := V) (q.vcomp s)
  obtain ⟨a,ha,ha'⟩ := exists_crossCoordinate ((b ≫ P.toBase) ≫ r) ((b ≫ P.toBase).appTop (F.at hk) * u)
  have base := schemeStackMapCompIso a _ _ ha ≪≫
    (schemeStackMapCompIso (b ≫ P.toBase) r _ rfl).symm ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (sm (b ≫ P.toBase)) er.symm
  obtain ⟨D,hD,e⟩ := hf V P.total N P.toBase q v sq b σ (by rw [hσ]; exact et)
    a base ⟨ho,he.trans (hw.trans ha'.symm)⟩
  exact @crossChart_zero P.total V N P.toBase P.prestableFamily (P.marking i) (P.marking_comp_toBase i) (P.isClosedImmersion_marking i)
    (fun t => P.range_marking_subset_smoothLocus i ⟨t,rfl⟩)
    b hb σ hσ u hu r a ha (F.at hk) ha' D hD _ _ _ e
end HodgeAtoms
