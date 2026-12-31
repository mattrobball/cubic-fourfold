module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_conormal_differential
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map.api
import HodgeAtoms.Nodes.pullback_obj_unit_iso_pullback_sections_le

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Limits TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

@[blueprint "conormal_square_compatible_differentials"]
theorem conormalSquareCompatibleDifferentials
    {T R : Type u} [CommRing T] [CommRing R]
    {U U' P Q : Scheme.{u}} [P.Over (Spec (.of T))] [Q.Over (Spec (.of R))]
    {i : U ⟶ P} {j : U' ⟶ Q} {g : U' ⟶ U} {r : Q ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion j] (comm : j ≫ r = g ≫ i)
    {Ω : P.Modules} {Ω' : Q.Modules} (t : P.relativeDifferentials T ⟶ Ω)
    (t' : Q.relativeDifferentials R ⟶ Ω')
    (m : (Scheme.Modules.pullback r).obj Ω ⟶ Ω')
    (compatible : ∀ (W : P.Opens) (x : Γ(P, W)),
      m.app ((Opens.map r.base).obj W)
          (r.pullbackSections Ω W (t.app W ((P.universalDerivation T).d x))) =
        t'.app ((Opens.map r.base).obj W) ((Q.universalDerivation R).d (r.app W x))) :
    let d := (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := T) i)).choose
    let d' := (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := R) j)).choose
    conormalSquareMap comm ≫ d' ≫ (Scheme.Modules.pullback j).map t' =
      (Scheme.Modules.pullback g).map (d ≫ (Scheme.Modules.pullback i).map t) ≫
        (Scheme.Modules.pullbackComp g i).hom.app Ω ≫
        (Scheme.Modules.pullbackCongr comm.symm).hom.app Ω ≫
        (Scheme.Modules.pullbackComp j r).inv.app Ω ≫
        (Scheme.Modules.pullback j).map m := by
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
  obtain ⟨Φ, hΦ, hsq⟩ := conormalSquareMap_spec (i := i) (i' := j) (h := g) (q := r) comm
  let κ : (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback i).obj i.ker.sheaf) ⟶
      (Scheme.Modules.pullback j).obj j.ker.sheaf :=
    (Scheme.Modules.pullbackComp g i).hom.app i.ker.sheaf ≫
      (Scheme.Modules.pullbackCongr comm.symm).hom.app i.ker.sheaf ≫
      (Scheme.Modules.pullbackComp j r).inv.app i.ker.sheaf ≫
      (Scheme.Modules.pullback j).map Φ
  suffices hmain : (Scheme.Modules.pullback g).map (d ≫ (Scheme.Modules.pullback i).map t) ≫
      (Scheme.Modules.pullbackComp g i).hom.app Ω ≫
      (Scheme.Modules.pullbackCongr comm.symm).hom.app Ω ≫
      (Scheme.Modules.pullbackComp j r).inv.app Ω ≫
      (Scheme.Modules.pullback j).map m = κ ≫ d' ≫ (Scheme.Modules.pullback j).map t' by
    have hκ : conormalSquareMap comm = (Scheme.Modules.pullback g).map a.hom ≫ κ ≫ b.inv := by
      rw [hsq]
      simp only [κ, Category.assoc]
      rfl
    have ha : a.hom ≫ d ≫ (Scheme.Modules.pullback i).map t =
        d₀ ≫ (Scheme.Modules.pullback i).map t :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (Scheme.Modules.pullback i).map t) (a.hom_inv_id_assoc d₀))
    rw [hκ]
    have e1 : ((Scheme.Modules.pullback g).map a.hom ≫ κ ≫ b.inv) ≫ d₀' ≫
          (Scheme.Modules.pullback j).map t' =
        (Scheme.Modules.pullback g).map a.hom ≫ κ ≫ d' ≫ (Scheme.Modules.pullback j).map t' :=
      (Category.assoc _ _ _).trans (congrArg ((Scheme.Modules.pullback g).map a.hom ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (κ ≫ ·) (Category.assoc _ _ _).symm)))
    refine e1.trans ((congrArg ((Scheme.Modules.pullback g).map a.hom ≫ ·) hmain.symm).trans ?_)
    exact ((Scheme.Modules.pullback g).map_comp_assoc a.hom
      (d ≫ (Scheme.Modules.pullback i).map t) _).symm.trans
      (congrArg (· ≫ _) ((Scheme.Modules.pullback g).congr_map ha))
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
    ← cancel_epi ((Scheme.Modules.pullbackCongr comm.symm).inv.app i.ker.sheaf)]
  apply Scheme.Modules.pullback_hom_ext
  intro W x
  -- Helper: `(pullbackCongr h.symm).inv` preserves pulled-back sections.
  have hcongr_inv : ∀ {f₁ f₂ : U' ⟶ P} (h : f₁ = f₂) (M : P.Modules) (s : Γ(M, W)),
      ((Scheme.Modules.pullbackCongr h).inv.app M).app (f₂ ⁻¹ᵁ W) (f₂.pullbackSections M W s) =
        f₁.pullbackSectionsLE M W (f₂ ⁻¹ᵁ W) (le_of_eq (by rw [h])) s := by
    intro f₁ f₂ h M s
    subst h
    simp [Scheme.Modules.pullbackCongr]
  have hΦx : ∀ (W : P.Opens) (x : Γ(i.ker.sheaf, W)),
      j.ker.sheafι.app (r ⁻¹ᵁ W) (Φ.app (r ⁻¹ᵁ W) (r.pullbackSections i.ker.sheaf W x)) =
        r.app W (i.ker.sheafι.app W x) := by
    intro W x
    have h := congrArg (fun (z : (Scheme.Modules.pullback r).obj i.ker.sheaf ⟶ _) =>
      z.app (r ⁻¹ᵁ W) (r.pullbackSections i.ker.sheaf W x)) hΦ
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h
    refine h.trans ?_
    refine (congrArg (fun z => (Scheme.Modules.pullbackObjUnitIso r).hom.app (r ⁻¹ᵁ W) z)
      (Scheme.Hom.pullbackSections_naturality r i.ker.sheaf W i.ker.sheafι x)).trans ?_
    erw [← Scheme.Hom.pullbackSectionsLE_self, HodgeAtoms.pullbackObjUnitIso_pullbackSectionsLE]
    rw [Scheme.Hom.appLE_eq_app]
  -- Compute the right-hand side on `(j ≫ r).pullbackSections i.ker.sheaf W x`.
  have hrhs :
      (((Scheme.Modules.pullbackCongr comm.symm).inv.app i.ker.sheaf ≫
        (Scheme.Modules.pullbackComp g i).inv.app i.ker.sheaf ≫
        κ ≫ d' ≫ (Scheme.Modules.pullback j).map t')).app ((j ≫ r) ⁻¹ᵁ W)
          ((j ≫ r).pullbackSections i.ker.sheaf W x) =
      j.pullbackSections Ω' (r ⁻¹ᵁ W)
        (t'.app (r ⁻¹ᵁ W) ((Q.universalDerivation R).d (r.app W (i.ker.sheafι.app W x)))) := by
    have hsimp :
        (Scheme.Modules.pullbackCongr comm.symm).inv.app i.ker.sheaf ≫
          (Scheme.Modules.pullbackComp g i).inv.app i.ker.sheaf ≫
          κ ≫ d' ≫ (Scheme.Modules.pullback j).map t' =
        (Scheme.Modules.pullbackComp j r).inv.app i.ker.sheaf ≫
          (Scheme.Modules.pullback j).map Φ ≫
          d' ≫ (Scheme.Modules.pullback j).map t' := by
      simp only [κ, Category.assoc, Iso.inv_hom_id_app_assoc]
    rw [hsimp, Scheme.Modules.pullbackComp_inv_comp_app_pullbackSections]
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    have hd_app : d'.app (j ⁻¹ᵁ (r ⁻¹ᵁ W))
        (j.pullbackSections j.ker.sheaf (r ⁻¹ᵁ W)
          (Φ.app (r ⁻¹ᵁ W) (r.pullbackSections i.ker.sheaf W x))) =
        j.pullbackSections (Q.relativeDifferentials R) (r ⁻¹ᵁ W)
          ((Q.universalDerivation R).d (j.ker.sheafι.app (r ⁻¹ᵁ W)
            (Φ.app (r ⁻¹ᵁ W) (r.pullbackSections i.ker.sheaf W x)))) :=
      (Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply j
        (φ := (d' : (Scheme.Modules.pullback j).obj j.ker.sheaf ⟶ _)) _ _).symm.trans
        ((hd' _ _).trans (j.pullbackSections_apply _ _ _).symm)
    rw [hΦx] at hd_app
    exact (congrArg (fun z => ((Scheme.Modules.pullback j).map t').app (j ⁻¹ᵁ (r ⁻¹ᵁ W)) z)
      hd_app).trans (Scheme.Hom.pullbackSections_naturality j _ (r ⁻¹ᵁ W) t' _)
  -- Compute the left-hand side on `(j ≫ r).pullbackSections i.ker.sheaf W x`.
  have hlhs :
      (((Scheme.Modules.pullbackCongr comm.symm).inv.app i.ker.sheaf ≫
        (Scheme.Modules.pullbackComp g i).inv.app i.ker.sheaf ≫
        (Scheme.Modules.pullback g).map (d ≫ (Scheme.Modules.pullback i).map t) ≫
        (Scheme.Modules.pullbackComp g i).hom.app Ω ≫
        (Scheme.Modules.pullbackCongr comm.symm).hom.app Ω ≫
        (Scheme.Modules.pullbackComp j r).inv.app Ω ≫
        (Scheme.Modules.pullback j).map m)).app ((j ≫ r) ⁻¹ᵁ W)
          ((j ≫ r).pullbackSections i.ker.sheaf W x) =
      j.pullbackSections Ω' (r ⁻¹ᵁ W)
        (t'.app (r ⁻¹ᵁ W) ((Q.universalDerivation R).d (r.app W (i.ker.sheafι.app W x)))) := by
    have hV : (j ≫ r) ⁻¹ᵁ W ≤ (g ≫ i) ⁻¹ᵁ W := le_of_eq (by rw [comm])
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
      rw [hd_app]
      exact Scheme.Hom.pullbackSections_naturality i _ W t _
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
    rw [hcongr_inv comm.symm i.ker.sheaf x]
    rw [Scheme.Hom.pullbackSectionsLE_comp i i.ker.sheaf W g (i ⁻¹ᵁ W) le_rfl hV x]
    refine (congrArg (fun z =>
      ((Scheme.Modules.pullback j).map m).app ((j ≫ r) ⁻¹ᵁ W)
        (((Scheme.Modules.pullbackComp j r).inv.app Ω).app ((j ≫ r) ⁻¹ᵁ W)
          (((Scheme.Modules.pullbackCongr comm.symm).hom.app Ω).app ((j ≫ r) ⁻¹ᵁ W)
            (((Scheme.Modules.pullbackComp g i).hom.app Ω).app ((j ≫ r) ⁻¹ᵁ W) z))))
      hstep2).trans ?_
    rw [Scheme.Hom.pullbackSectionsLE_comp_hom i Ω W g (i ⁻¹ᵁ W) le_rfl hV]
    rw [Scheme.Hom.pullbackSectionsLE_congr (g ≫ i) Ω W ((j ≫ r) ⁻¹ᵁ W) _ comm.symm]
    rw [Scheme.Hom.pullbackSectionsLE_self]
    rw [Scheme.Hom.pullbackSections_comp r Ω W j]
    exact (Scheme.Hom.pullbackSections_naturality j ((Scheme.Modules.pullback r).obj Ω)
      (r ⁻¹ᵁ W) m _).trans
      (congrArg (j.pullbackSections Ω' (r ⁻¹ᵁ W))
        (compatible W (i.ker.sheafι.app W x)))
  simpa only [Category.assoc] using hlhs.trans hrhs.symm

end HodgeAtoms.Stack
