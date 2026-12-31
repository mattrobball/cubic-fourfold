module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation_restrictions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_nice_split.ext_zero_of_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.«relative_cotangent_augmented_topos.relativeCechEtaleLiftPostcompose»
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_split_join_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation_restrictions.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_postcompose_natural

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open Stacks.Cohomology.SheafOfSets

namespace HodgeAtoms.Stack

universe w u

set_option quotPrecheck false in
local notation "CechDiagram" X:arg hS:arg f:arg hf:arg a:arg =>
  strictifyRepresentedDiagram
    (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2)

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor)

/-- The map underlying the postcomposite of a lift is the composite of the maps. -/
private theorem postcompose_liftedMap (hX : IsDeligneMumford X)
    {C : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a)}
    {V W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (k : V ⟶ W)
    (l : relativeCechEtaleLift hS f hf a C V) :
    (relativeCechEtaleLiftPostcompose hS f hf a hX k l).liftedMap = l.liftedMap ≫ k.φ := by
  rfl

/-- Let `W` be an étale chart of `X` over which the degree-zero lift `p` has a section, every lift
factors through `p`, and the kernel pair of `p` is given by the two faces. Let `K` be a sheaf of
abelian groups on the étale site of the relative Čech nerve which extends to a sheaf on all spaces
over the members of the nerve with invertible restrictions along arrows with invertible map of
spaces. Then every positive-degree class with values in `K` over the sheaf of lifts to `W` dies
after an étale covering of `W`. -/
theorem exists_covering_ext_eq_zero_of_split_chart (hX : IsDeligneMumford X)
    [HasExt.{w} (Sheaf (SimplicialSpaceEtaleSite.topology (CechDiagram X hS f hf a))
      AddCommGrpCat.{u + 1})]
    (K : Sheaf (SimplicialSpaceEtaleSite.topology (CechDiagram X hS f hf a)) AddCommGrpCat.{u + 1})
    (K' : Sheaf (SimplicialSpaceEtaleSite.topology (CechDiagram X hS f hf a) ⊤)
      AddCommGrpCat.{u + 1})
    (θ : K ⟶ ((chartInclusion (CechDiagram X hS f hf a)
      @IsEtaleSpaceHom).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
        (SimplicialSpaceEtaleSite.topology (CechDiagram X hS f hf a))
        (SimplicialSpaceEtaleSite.topology (CechDiagram X hS f hf a) ⊤)).obj K')
    [IsIso θ]
    (hK' : ∀ {b c : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a) ⊤} (β : b ⟶ c),
      IsIso β.hom.left → IsIso (K'.obj.map β.op))
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U E : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
    (p : relativeCechEtaleLift hS f hf a U W) (d₀ d₁ : E ⟶ U) (σ : W.V ⟶ U.obj.left)
    (hU : U.obj.right.unop.len = 0) (hE : E.obj.right.unop.len = 1)
    (hfac : ∀ (C : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
      (l : (relativeCechEtalePullbackRepresentable hS f hf a W).obj (op C)),
      ∃ k : C ⟶ U, (relativeCechEtalePullbackRepresentable hS f hf a W).map k.op p = l)
    (hedge : (relativeCechEtalePullbackRepresentable hS f hf a W).map d₀.op p =
      (relativeCechEtalePullbackRepresentable hS f hf a W).map d₁.op p)
    (hpb : IsPullback d₀.hom.left d₁.hom.left p.liftedMap p.liftedMap)
    (hσ : σ ≫ p.liftedMap = 𝟙 W.V)
    (h₀ : ∀ i, (SemiSimplexCategory.homEquiv d₀.hom.right.unop i).val = 0)
    (h₁ : ∀ i, (SemiSimplexCategory.homEquiv d₁.hom.right.unop i).val = 1)
    (L : Sheaf (SimplicialSpaceEtaleSite.topology (CechDiagram X hS f hf a)) (Type (u + 1)))
    (e : L.obj ≅ relativeCechEtalePullbackRepresentable hS f hf a W) (n : ℕ)
    (ξ : Ext.{w} (freeAbelianSheafOn (SimplicialSpaceEtaleSite.topology (CechDiagram X hS f hf a)) L)
      K (n + 1)) :
    ∃ R ∈ etaleSpaceCoverings.{u} W.V, ∀ ⦃V' : AlgSpace.{u}⦄ (t : V' ⟶ W.V), R t →
      ∀ (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (k : Z ⟶ W) (h : Z.V ⟶ V')
        (_ : h ≫ t = k.φ)
        (L' : Sheaf (SimplicialSpaceEtaleSite.topology (CechDiagram X hS f hf a)) (Type (u + 1)))
        (e' : L'.obj ≅ relativeCechEtalePullbackRepresentable hS f hf a Z) (m : L' ⟶ L)
        (_ : ∀ (C : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
          (l : relativeCechEtaleLift hS f hf a C Z),
          e.hom.app (op C) (m.hom.app (op C) (e'.inv.app (op C) l)) =
            relativeCechEtaleLiftPostcompose hS f hf a hX k l),
        (Ext.mk₀ (freeAbelianSheafOnMap
          (SimplicialSpaceEtaleSite.topology (CechDiagram X hS f hf a)) m)).comp ξ
            (zero_add _) = 0 := by
  obtain ⟨J, ι, v, q, hqι, hqv, hqn, g, hg₀, hg₁, hgs⟩ :=
    relativeCechSplitJoinFunctor hS f hf a W U E p σ hσ d₀ d₁ hU hE h₀ h₁ hedge
  have hg : (𝟙 U.obj.left) ≫ p.liftedMap = (p.liftedMap ≫ σ) ≫ p.liftedMap := by
    rw [Category.id_comp, Category.assoc, hσ, Category.comp_id]
  let s : U.obj.left ⟶ E.obj.left := hpb.lift (𝟙 U.obj.left) (p.liftedMap ≫ σ) hg
  have hs₀ : s ≫ d₀.hom.left = 𝟙 _ := hpb.lift_fst _ _ _
  have hs₁ : s ≫ d₁.hom.left = p.liftedMap ≫ σ := hpb.lift_snd _ _ _
  -- the element of `L` over `U` given by the lift `p`, and its restrictions
  have hinv : ∀ {C C' : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a)} (j : C ⟶ C')
      (l : relativeCechEtaleLift hS f hf a C' W),
      L.obj.map j.op (e.inv.app (op C') l) = e.inv.app (op C)
        ((relativeCechEtalePullbackRepresentable hS f hf a W).map j.op l) := fun j l =>
    (NatTrans.naturality_apply e.inv j.op l).symm
  obtain ⟨R, hR, H⟩ := exists_covering_ext_eq_zero_of_contraction (CechDiagram X hS f hf a) L K K'
    θ hK' U (e.inv.app (op U) p) W.V σ J ι v n ξ
  refine ⟨R, hR, fun V' t ht Z k h hk L' e' m hm => ?_⟩
  let c : ∀ C : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a), L'.obj.obj (op C) →
      relativeCechEtaleLift hS f hf a C Z := fun C y => e'.hom.app (op C) y
  let c' : ∀ C : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a), L'.obj.obj (op C) →
      relativeCechEtaleLift hS f hf a C W := fun C y =>
    relativeCechEtaleLiftPostcompose hS f hf a hX k (c C y)
  have hc : ∀ {C C' : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a)} (r : C ⟶ C')
      (y : L'.obj.obj (op C')), c C (L'.obj.map r.op y) =
        (relativeCechEtalePullbackRepresentable hS f hf a Z).map r.op (c C' y) := fun r y =>
    NatTrans.naturality_apply e'.hom r.op y
  have hc' : ∀ {C C' : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a)} (r : C ⟶ C')
      (y : L'.obj.obj (op C')), c' C (L'.obj.map r.op y) =
        (relativeCechEtalePullbackRepresentable hS f hf a W).map r.op (c' C' y) := fun r y =>
    (congrArg (relativeCechEtaleLiftPostcompose hS f hf a hX k) (hc r y)).trans
      ((relativeCechEtaleLiftPostcompose_natural hS f hf a hX).1 k r (c _ y)).symm
  have hlift : ∀ (C : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
      (y : L'.obj.obj (op C)), (c' C y).liftedMap = ((c C y).liftedMap ≫ h) ≫ t := fun C y =>
    (postcompose_liftedMap hS f hf a hX k (c C y)).trans
      ((congrArg ((c C y).liftedMap ≫ ·) hk).symm.trans (Category.assoc _ _ _).symm)
  have hmc : ∀ (C : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
      (y : L'.obj.obj (op C)), m.hom.app (op C) y = e.inv.app (op C) (c' C y) := fun C y => by
    have h₂ := hm C (c C y)
    have h₃ : e'.inv.app (op C) (c C y) = y := e'.hom_inv_id_app_apply (op C) y
    rw [h₃] at h₂
    exact (e.hom_inv_id_app_apply (op C) _).symm.trans (congrArg (e.inv.app (op C)) h₂)
  refine H t ht L' m (fun C y => (c C y).liftedMap ≫ h) ?_ (fun C y => q C (c' C y)) ?_ ?_ ?_ ?_
  · intro C C' r y
    refine (congrArg (fun l => relativeCechEtaleLift.liftedMap l ≫ h) (hc r y)).trans ?_
    refine (congrArg (· ≫ h)
      (relativeCechEtalePullbackRepresentable_map_liftedMap hS f hf a (c C' y) r)).trans ?_
    exact Category.assoc _ _ _
  · intro C C' r y
    refine Eq.trans ?_ (hqn r (c' C' y))
    exact congrArg (fun l => q C l ≫ (CechDiagram X hS f hf a).map (J.map r.hom.right)) (hc' r y)
  · intro C y
    exact hqι C _
  · intro C y
    refine (hqv C (c' C y)).trans ?_
    refine (congrArg (· ≫ σ ≫ U.obj.hom) (hlift C y)).trans ?_
    exact Category.assoc _ _ _
  · intro C y
    obtain ⟨j, hj⟩ := hfac C (c' C y)
    have hjl : (c' C y).liftedMap = j.hom.left ≫ p.liftedMap :=
      (congrArg relativeCechEtaleLift.liftedMap hj).symm.trans
        (relativeCechEtalePullbackRepresentable_map_liftedMap hS f hf a p j)
    refine ⟨E, j, d₀, d₁, j.hom.left ≫ s, J.map j.hom.right ≫ g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hinv j p).trans ((congrArg (e.inv.app (op C)) hj).trans (hmc C y).symm)
    · exact (hinv d₀ p).trans ((congrArg (e.inv.app (op E)) hedge).trans (hinv d₁ p).symm)
    · refine (congrArg (q C (c' C y) ≫ ·)
        ((CechDiagram X hS f hf a).map_comp (J.map j.hom.right) g)).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      have h₂ : q C (c' C y) ≫ (CechDiagram X hS f hf a).map (J.map j.hom.right) =
          j.hom.left ≫ q U p :=
        (congrArg (fun l => q C l ≫ (CechDiagram X hS f hf a).map (J.map j.hom.right))
          hj).symm.trans (hqn j p)
      refine (congrArg (· ≫ (CechDiagram X hS f hf a).map g) h₂).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      exact (congrArg (j.hom.left ≫ ·) (hgs s hs₀ hs₁)).trans (Category.assoc _ _ _).symm
    · exact (Category.assoc _ _ _).trans
        ((congrArg (j.hom.left ≫ ·) hs₀).trans (Category.comp_id _))
    · refine (Category.assoc _ _ _).trans ((congrArg (j.hom.left ≫ ·) hs₁).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ) hjl).symm.trans ?_)
      exact (congrArg (· ≫ σ) (hlift C y)).trans (Category.assoc _ _ _)
    · refine (Category.assoc _ _ _).trans ((congrArg (J.map j.hom.right ≫ ·) hg₀).trans ?_)
      exact ι.naturality j.hom.right
    · refine (Category.assoc _ _ _).trans ((congrArg (J.map j.hom.right ≫ ·) hg₁).trans ?_)
      exact (v.naturality j.hom.right).trans (Category.comp_id _)

end HodgeAtoms.Stack
