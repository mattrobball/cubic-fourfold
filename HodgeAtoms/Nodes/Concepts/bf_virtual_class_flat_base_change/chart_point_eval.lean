module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_point_mate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.pullback_naturality.mate

public section

open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
private theorem chartPointMate_clean
    {C₀ C₁ D₀ D₁ : Type u} [SmallCategory C₀] [SmallCategory C₁] [SmallCategory D₀]
    [SmallCategory D₁]
    {J₀ : GrothendieckTopology C₀} {J₁ : GrothendieckTopology C₁}
    {K₀ : GrothendieckTopology D₀} {K₁ : GrothendieckTopology D₁}
    [J₀.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [K₀.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [K₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J₀ AddCommGrpCat.{u}] [J₀.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify J₁ AddCommGrpCat.{u}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify K₀ AddCommGrpCat.{u}] [K₀.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify K₁ AddCommGrpCat.{u}] [K₁.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {R₀ : Sheaf J₀ CommRingCat.{u}} {R₁ : Sheaf J₁ CommRingCat.{u}}
    {S₀ : Sheaf K₀ CommRingCat.{u}} {S₁ : Sheaf K₁ CommRingCat.{u}}
    (g : RingedToposMorphism R₀ R₁) (v' : RingedToposMorphism R₁ S₁)
    (v : RingedToposMorphism R₀ S₀) (g' : RingedToposMorphism S₀ S₁)
    (e : RingedToposMorphism.Iso (RingedToposMorphism.comp g v') (RingedToposMorphism.comp v g'))
    {A : SheafOfModules.{u} (ringCatSheaf S₀)} {N : SheafOfModules.{u} (ringCatSheaf S₁)}
    (m : A ⟶ (moduleDirectImage g').obj N) :
    let W0 := SheafOfModules.toSheaf (ringCatSheaf S₀) ⋙ sheafCompose K₀ (forget AddCommGrpCat.{u})
    let W' := SheafOfModules.toSheaf (ringCatSheaf S₁) ⋙ sheafCompose K₁ (forget AddCommGrpCat.{u})
    ∃ k : (moduleDirectImage v).obj A ⟶ (moduleDirectImage g).obj ((moduleDirectImage v').obj N),
      ∀ (W : C₀ᵒᵖ) (s : ((moduleDirectImage v).obj A).val.obj W),
        HEq ((e.toGeometricIso.beta.inv.app (W'.obj N)).hom.app W
          ((v.geometric.R.map (W0.map m)).hom.app W s)) (k.val.app W s) := by
  intro W0 W'
  obtain ⟨k, hk⟩ := chartPointMate_square g v' v g' e m
  have hg : (eqToIso (moduleDirectImage_comp_underlying g')).hom.app N = 𝟙 _ := by ext a x; rfl
  have hv : (eqToIso (moduleDirectImage_comp_underlying v)).hom.app A = 𝟙 _ := by ext a x; rfl
  refine ⟨k, ?_⟩
  intro W s
  have h := hk W s
  rw [hg, hv] at h
  erw [v.geometric.R.map_id] at h
  exact h

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.SchemeEtaleZariski

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

attribute [local irreducible] etaleZariskiRingedToposMorphism inducedEtaleRingedToposMorphism

/-- The chart mate on every Zariski open is induced by a single module morphism. -/
theorem exists_chartPointMate {U P : Scheme.{u}} (i : U ⟶ P)
    (A : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P)))
    (B : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U))) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let εP := etaleZariskiRingedToposMorphism P
    let εU := etaleZariskiRingedToposMorphism U
    let z := zariskiLiftedRingedToposMorphism.{u,u+1} i
    ∀ m : A ⟶ (moduleDirectImage g).obj B,
    ∃ k : (moduleDirectImage εP).obj A ⟶ (moduleDirectImage z).obj ((moduleDirectImage εU).obj B),
      ∀ (W : P.Opens) (s : (schemeEtaleZariskiModulePresheaf P A).obj (op W)),
        HEq (k.val.app (op (AsSmall.equiv.functor.obj W)) s) (chartMateSection i m W s) := by
  intro hP hU g εP εU z m
  obtain ⟨k, hk⟩ := chartPointMate_clean z εU εP g (schemeEtaleZariskiRingedSquare i).choose m
  refine ⟨k, ?_⟩
  intro W s
  have h := hk (op (AsSmall.equiv.functor.obj W)) s
  have t := chartMateSection_def i (P := A) (Q := B) m W s
  dsimp only [εP, εU, g, hP, hU] at h
  exact h.symm.trans (heq_of_eq t.symm)

end HodgeAtoms.Stack
