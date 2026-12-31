module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_conormal_differential
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Limits TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility on ambient functions implies compatibility on conormal sheaves. -/
@[blueprint "conormal_differential_of_compatible_derivations"]
theorem conormalDifferentialOfCompatibleDerivations
    {T R : Type u} [CommRing T] [CommRing R]
    {U U' P Q : Scheme.{u}} [P.Over (Spec (.of T))] [Q.Over (Spec (.of R))]
    {i : U ⟶ P} {j : U' ⟶ Q} {g : U' ⟶ U} {r : Q ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion j] (sq : IsPullback j g r i)
    {Ω : P.Modules} (t : P.relativeDifferentials T ⟶ Ω)
    (m : (Scheme.Modules.pullback r).obj Ω ⟶ Q.relativeDifferentials R)
    (compatible : ∀ (W : P.Opens) (x : Γ(P, W)),
      m.app ((Opens.map r.base).obj W)
          (r.pullbackSections Ω W (t.app W ((P.universalDerivation T).d x))) =
        (Q.universalDerivation R).d (r.app W x)) :
    let d := (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := T) i)).choose
    let d' := (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := R) j)).choose
    (Scheme.Modules.pullback g).map (d ≫ (Scheme.Modules.pullback i).map t) ≫
      (Scheme.Modules.pullbackComp g i).hom.app Ω ≫
      (Scheme.Modules.pullbackCongr sq.w.symm).hom.app Ω ≫
      (Scheme.Modules.pullbackComp j r).inv.app Ω ≫
      (Scheme.Modules.pullback j).map m =
    conormalCartesianMap sq ≫ d' := by
  intro d₀ d₀'
  -- Read both differentials on the pulled-back ideal sheaves.
  let a : Iso (C := U.Modules) i.conormal.obj ((Scheme.Modules.pullback i).obj i.ker.sheaf) :=
    i.conormalObjIsoPullbackKer
  let b : Iso (C := U'.Modules) j.conormal.obj ((Scheme.Modules.pullback j).obj j.ker.sheaf) :=
    j.conormalObjIsoPullbackKer
  let d : (Scheme.Modules.pullback i).obj i.ker.sheaf ⟶
    (Scheme.Modules.pullback i).obj (P.relativeDifferentials T) := a.inv ≫ d₀
  let d' : (Scheme.Modules.pullback j).obj j.ker.sheaf ⟶
    (Scheme.Modules.pullback j).obj (Q.relativeDifferentials R) := b.inv ≫ d₀'
  let κ : (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback i).obj i.ker.sheaf) ⟶
      (Scheme.Modules.pullback j).obj j.ker.sheaf :=
    (Scheme.Modules.pullbackComp g i).hom.app i.ker.sheaf ≫
      (Scheme.Modules.pullbackCongr sq.w.symm).hom.app i.ker.sheaf ≫
      (Scheme.Modules.pullbackComp j r).inv.app i.ker.sheaf ≫
      (Scheme.Modules.pullback j).map (i.ker.pullbackSheafHom r ≫
        eqToHom (congrArg Scheme.IdealSheafData.sheaf
          (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i sq).symm))
  suffices hmain : (Scheme.Modules.pullback g).map (d ≫ (Scheme.Modules.pullback i).map t) ≫
      (Scheme.Modules.pullbackComp g i).hom.app Ω ≫
      (Scheme.Modules.pullbackCongr sq.w.symm).hom.app Ω ≫
      (Scheme.Modules.pullbackComp j r).inv.app Ω ≫
      (Scheme.Modules.pullback j).map m = κ ≫ d' by
    have hκ : conormalCartesianMap sq = (Scheme.Modules.pullback g).map a.hom ≫ κ ≫ b.inv := by
      simp only [κ, Category.assoc]
      rfl
    have ha : a.hom ≫ d ≫ (Scheme.Modules.pullback i).map t =
        d₀ ≫ (Scheme.Modules.pullback i).map t := 
      (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (Scheme.Modules.pullback i).map t) (a.hom_inv_id_assoc d₀))
    rw [hκ, ← ha, Functor.map_comp, Category.assoc, Category.assoc, Category.assoc]
    exact congrArg ((Scheme.Modules.pullback g).map a.hom ≫ ·) hmain
  have hd : ∀ (W : P.Opens) (x : Γ(i.ker.sheaf, W)),
      ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ d).app W x =
        ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (P.relativeDifferentials T)).app W
          ((P.universalDerivation T).d (i.ker.sheafι.app W x)) :=
    (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := T) i)).choose_spec
  have hd' : ∀ (W : Q.Opens) (x : Γ(j.ker.sheaf, W)),
      ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _ d').app W x =
        ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app (Q.relativeDifferentials R)).app W
          ((Q.universalDerivation R).d (j.ker.sheafι.app W x)) :=
    (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := R) j)).choose_spec
  -- Precompose both sides with the canonical isomorphism `(j ≫ r)^* I ≅ g^* i^* I`.
  rw [← cancel_epi ((Scheme.Modules.pullbackComp g i).inv.app i.ker.sheaf),
    ← cancel_epi ((Scheme.Modules.pullbackCongr sq.w.symm).inv.app i.ker.sheaf)]
  apply Scheme.Modules.pullback_hom_ext
  intro W x
  -- Helper: `(pullbackCongr h.symm).inv` preserves pulled-back sections.
  have hcongr_inv : ∀ {f₁ f₂ : U' ⟶ P} (h : f₁ = f₂) (M : P.Modules) (s : Γ(M, W)),
      ((Scheme.Modules.pullbackCongr h).inv.app M).app (f₂ ⁻¹ᵁ W) (f₂.pullbackSections M W s) =
        f₁.pullbackSectionsLE M W (f₂ ⁻¹ᵁ W) (le_of_eq (by rw [h])) s := by
    intro f₁ f₂ h M s
    subst h
    simp [Scheme.Modules.pullbackCongr]
  -- Helper: transport along `eqToHom` of equal ideal sheaves commutes with `sheafι`.
  have heqToHom_sheafι : ∀ {I₁ I₂ : Q.IdealSheafData} (h : I₁ = I₂) (V : Q.Opens)
      (s : Γ(I₁.sheaf, V)),
      I₂.sheafι.app V ((eqToHom (congrArg Scheme.IdealSheafData.sheaf h)).app V s) =
        I₁.sheafι.app V s := by
    intro I₁ I₂ h V s
    subst h
    simp
  -- Compute the right-hand side on `(j ≫ r).pullbackSections i.ker.sheaf W x`.
  have hrhs :
      (((Scheme.Modules.pullbackCongr sq.w.symm).inv.app i.ker.sheaf ≫
        (Scheme.Modules.pullbackComp g i).inv.app i.ker.sheaf ≫
        κ ≫ d')).app ((j ≫ r) ⁻¹ᵁ W)
          ((j ≫ r).pullbackSections i.ker.sheaf W x) =
      j.pullbackSections (Q.relativeDifferentials R) (r ⁻¹ᵁ W)
        ((Q.universalDerivation R).d (r.app W (i.ker.sheafι.app W x))) := by
    have hsimp :
        (Scheme.Modules.pullbackCongr sq.w.symm).inv.app i.ker.sheaf ≫
          (Scheme.Modules.pullbackComp g i).inv.app i.ker.sheaf ≫
          κ ≫ d' =
        (Scheme.Modules.pullbackComp j r).inv.app i.ker.sheaf ≫
          (Scheme.Modules.pullback j).map
            (i.ker.pullbackSheafHom r ≫
              eqToHom (congrArg Scheme.IdealSheafData.sheaf
                (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i sq).symm)) ≫
          d' := by
      simp only [κ, Category.assoc, Iso.inv_hom_id_app_assoc]
    rw [hsimp, Scheme.Modules.pullbackComp_inv_comp_app_pullbackSections]
    rw [← Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply, hd',
      ← Scheme.Hom.pullbackSections_apply]
    congr 2
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    rw [heqToHom_sheafι (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i sq).symm,
      Scheme.Hom.pullbackSections_apply,
      Scheme.IdealSheafData.pullbackSheafHom_app_unit_app,
      Scheme.IdealSheafData.sheafι_app_sectionMk]
  -- Compute the left-hand side on `(j ≫ r).pullbackSections i.ker.sheaf W x`.
  have hlhs :
      (((Scheme.Modules.pullbackCongr sq.w.symm).inv.app i.ker.sheaf ≫
        (Scheme.Modules.pullbackComp g i).inv.app i.ker.sheaf ≫
        (Scheme.Modules.pullback g).map (d ≫ (Scheme.Modules.pullback i).map t) ≫
        (Scheme.Modules.pullbackComp g i).hom.app Ω ≫
        (Scheme.Modules.pullbackCongr sq.w.symm).hom.app Ω ≫
        (Scheme.Modules.pullbackComp j r).inv.app Ω ≫
        (Scheme.Modules.pullback j).map m)).app ((j ≫ r) ⁻¹ᵁ W)
          ((j ≫ r).pullbackSections i.ker.sheaf W x) =
      j.pullbackSections (Q.relativeDifferentials R) (r ⁻¹ᵁ W)
        ((Q.universalDerivation R).d (r.app W (i.ker.sheafι.app W x))) := by
    have hV : (j ≫ r) ⁻¹ᵁ W ≤ (g ≫ i) ⁻¹ᵁ W := le_of_eq (by rw [sq.w])
    have hstep1 :
        (d ≫ (Scheme.Modules.pullback i).map t).app (i ⁻¹ᵁ W)
          (i.pullbackSections i.ker.sheaf W x) =
        i.pullbackSections Ω W (t.app W ((P.universalDerivation T).d (i.ker.sheafι.app W x))) := by
      simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
      have hd_app : d.app (i ⁻¹ᵁ W) (i.pullbackSections i.ker.sheaf W x) =
          i.pullbackSections (P.relativeDifferentials T) W
            ((P.universalDerivation T).d (i.ker.sheafι.app W x)) :=
        (Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply i
          (φ := (d : (Scheme.Modules.pullback i).obj i.ker.sheaf ⟶ _)) W x).symm.trans
          ((hd W x).trans (i.pullbackSections_apply _ W _).symm)
      rw [hd_app, Scheme.Hom.pullbackSections_naturality]
    have hstep2 :
        (Scheme.Modules.Hom.app
            (M := (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback i).obj i.ker.sheaf))
            ((Scheme.Modules.pullback g).map (d ≫ (Scheme.Modules.pullback i).map t))
            ((j ≫ r) ⁻¹ᵁ W))
            (g.pullbackSectionsLE ((Scheme.Modules.pullback i).obj i.ker.sheaf) (i ⁻¹ᵁ W)
              ((j ≫ r) ⁻¹ᵁ W) hV (i.pullbackSectionsLE i.ker.sheaf W (i ⁻¹ᵁ W) le_rfl x)) =
        g.pullbackSectionsLE ((Scheme.Modules.pullback i).obj Ω) (i ⁻¹ᵁ W) ((j ≫ r) ⁻¹ᵁ W) hV
          (i.pullbackSectionsLE Ω W (i ⁻¹ᵁ W) le_rfl
            (t.app W ((P.universalDerivation T).d (i.ker.sheafι.app W x)))) := by
      refine (Scheme.Hom.pullbackSectionsLE_naturality g
        ((Scheme.Modules.pullback i).obj i.ker.sheaf) (i ⁻¹ᵁ W) ((j ≫ r) ⁻¹ᵁ W) hV
        (φ := (d ≫ (Scheme.Modules.pullback i).map t :
          (Scheme.Modules.pullback i).obj i.ker.sheaf ⟶ _))
        (i.pullbackSectionsLE i.ker.sheaf W (i ⁻¹ᵁ W) le_rfl x)).trans ?_
      refine congrArg (g.pullbackSectionsLE ((Scheme.Modules.pullback i).obj Ω) (i ⁻¹ᵁ W)
        ((j ≫ r) ⁻¹ᵁ W) hV) ?_
      rw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSectionsLE_self]
      exact hstep1
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    rw [hcongr_inv sq.w.symm i.ker.sheaf x]
    rw [Scheme.Hom.pullbackSectionsLE_comp i i.ker.sheaf W g (i ⁻¹ᵁ W) le_rfl hV x]
    refine (congrArg (fun z =>
      ((Scheme.Modules.pullback j).map m).app ((j ≫ r) ⁻¹ᵁ W)
        (((Scheme.Modules.pullbackComp j r).inv.app Ω).app ((j ≫ r) ⁻¹ᵁ W)
          (((Scheme.Modules.pullbackCongr sq.w.symm).hom.app Ω).app ((j ≫ r) ⁻¹ᵁ W)
            (((Scheme.Modules.pullbackComp g i).hom.app Ω).app ((j ≫ r) ⁻¹ᵁ W) z))))
      hstep2).trans ?_
    rw [Scheme.Hom.pullbackSectionsLE_comp_hom i Ω W g (i ⁻¹ᵁ W) le_rfl hV]
    rw [Scheme.Hom.pullbackSectionsLE_congr (g ≫ i) Ω W ((j ≫ r) ⁻¹ᵁ W) _ sq.w.symm]
    rw [Scheme.Hom.pullbackSectionsLE_self]
    rw [Scheme.Hom.pullbackSections_comp r Ω W j]
    exact (Scheme.Hom.pullbackSections_naturality j ((Scheme.Modules.pullback r).obj Ω)
      (r ⁻¹ᵁ W) m _).trans
      (congrArg (j.pullbackSections (Q.relativeDifferentials R) (r ⁻¹ᵁ W))
        (compatible W (i.ker.sheafι.app W x)))
  simpa only [Category.assoc] using hlhs.trans hrhs.symm

end HodgeAtoms.Stack
