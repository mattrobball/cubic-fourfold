module

public import HodgeAtoms.Nodes.«def».relative_proj_serre_twist_algebra.degree_components_descend.transport_cocycle
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.Stack

universe u

/-- Two compatible pullback comparisons compose to a comparison of the composites. -/
theorem quotient_pullback_comp {P Q Z S' S : Scheme.{u}}
    (a : P ⟶ Q) (b : Q ⟶ Z) (r : Z ⟶ S) (r₁ : Q ⟶ S') (r₂ : P ⟶ S') (g : S' ⟶ S)
    (hb : b ≫ r = r₁ ≫ g) (ha : a ≫ r₁ = r₂) (hc : r₂ ≫ g = (a ≫ b) ≫ r)
    {M : S.Modules} {N N' : S'.Modules} (θ : (pullback g).obj M ⟶ N) (φ : N ⟶ N')
    (m : (pullback g).obj M ⟶ N') (hm : θ ≫ φ = m)
    {L : Z.Modules} {L₁ : Q.Modules} {L₂ : P.Modules}
    (q : (pullback r).obj M ⟶ L) (q₁ : (pullback r₁).obj N ⟶ L₁)
    (q₂ : (pullback r₂).obj N' ⟶ L₂)
    (tb : (pullback b).obj L ⟶ L₁) (ta : (pullback a).obj L₁ ⟶ L₂)
    (hbase : (pullbackComp b r).inv.app M ≫ (pullback b).map q ≫ tb =
      (pullbackCongr hb).hom.app M ≫ (pullbackComp r₁ g).inv.app M ≫
        (pullback r₁).map θ ≫ q₁)
    (hepi : (pullbackComp a r₁).inv.app N ≫ (pullback a).map q₁ ≫ ta =
      (pullbackCongr ha).hom.app N ≫ (pullback r₂).map φ ≫ q₂) :
    (pullbackComp r₂ g).hom.app M ≫ (pullbackCongr hc).hom.app M ≫
      (pullbackComp (a ≫ b) r).inv.app M ≫ (pullback (a ≫ b)).map q ≫
      ((pullbackComp a b).inv.app L ≫ (pullback a).map tb ≫ ta) =
      (pullback r₂).map m ≫ q₂ := by
  have hcancel : ∀ {X Y : Scheme.{u}} {f f' : X ⟶ Y} (h : f = f') (M : Y.Modules),
      (pullbackCongr h.symm).hom.app M ≫ (pullbackCongr h).hom.app M = 𝟙 _ := by
    intro X Y f f' h M
    subst f'
    simp [pullbackCongr]
  have hmid : (pullbackComp r₁ g).hom.app M ≫ (pullbackCongr hb.symm).hom.app M ≫
        ((pullbackComp b r).inv.app M ≫ (pullback b).map q ≫ tb) =
      (pullback r₁).map θ ≫ q₁ := by
    rw [hbase]
    simp only [reassoc_of% (hcancel hb M), Iso.hom_inv_id_app_assoc]
  have htransport :=
    HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.pullbackComp_transport_coherence
      a r₁ r₂ g (b ≫ r) ((a ≫ b) ≫ r) hb.symm hc ha
      (Category.assoc a b r).symm M
      ((pullbackComp b r).inv.app M ≫ (pullback b).map q ≫ tb)
  rw [hmid, Functor.map_comp] at htransport
  have hpost := congrArg (· ≫ ta) htransport
  have hleft : (pullbackCongr ha.symm).hom.app ((pullback g).obj M) ≫
      (pullbackComp a r₁).inv.app ((pullback g).obj M) ≫
      (pullback a).map ((pullback r₁).map θ) ≫ (pullback a).map q₁ ≫ ta =
      (pullback r₂).map m ≫ q₂ := by
    change (pullbackCongr ha.symm).hom.app ((pullback g).obj M) ≫
      (pullbackComp a r₁).inv.app ((pullback g).obj M) ≫
      (pullback r₁ ⋙ pullback a).map θ ≫ (pullback a).map q₁ ≫ ta = _
    rw [← (pullbackComp a r₁).inv.naturality_assoc θ]
    rw [← (pullbackCongr ha.symm).hom.naturality_assoc θ]
    rw [hepi]
    simp only [reassoc_of% (hcancel ha N)]
    have hmap : (pullback r₂).map θ ≫ (pullback r₂).map φ = (pullback r₂).map m :=
      ((pullback r₂).map_comp _ _).symm.trans (congrArg ((pullback r₂).map ·) hm)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ q₂) hmap)
  have hright : (pullbackCongr (Category.assoc a b r)).hom.app M ≫
      (pullbackComp a (b ≫ r)).inv.app M ≫
      (pullback a).map ((pullbackComp b r).inv.app M ≫ (pullback b).map q ≫ tb) =
      (pullbackComp (a ≫ b) r).inv.app M ≫ (pullback (a ≫ b)).map q ≫
      (pullbackComp a b).inv.app L ≫ (pullback a).map tb := by
    simp only [Functor.map_comp]
    rw [pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc a b r M]
    have hcast : ∀ {X Y : Scheme.{u}} {f f' : X ⟶ Y} (h : f = f') (M : Y.Modules),
        (pullbackCongr h).hom.app M = eqToHom (congrArg (fun k ↦ (pullback k).obj M) h) := by
      intro X Y f f' h M
      subst f'
      simp [pullbackCongr]
    rw [hcast (Category.assoc a b r) M]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    change (pullbackComp (a ≫ b) r).inv.app M ≫
      (pullbackComp a b).inv.app ((pullback r).obj M) ≫
      (pullback b ⋙ pullback a).map q ≫ (pullback a).map tb = _
    rw [← (pullbackComp a b).inv.naturality_assoc q]
  simp only [Category.assoc] at hpost
  rw [hleft, reassoc_of% hright] at hpost
  simpa only [Category.assoc] using hpost.symm

end HodgeAtoms.Stack
