module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.Stack

universe u

/-- A factorization of module maps over a square persists after pulling the square
back along a second commutative square and identifying the targets by isomorphisms. -/
@[blueprint "module_quotient_square_transport"]
theorem moduleQuotient_square_transport {X X' Y Y' S S' : Scheme.{u}}
    (f : X' ⟶ X) (k : Y' ⟶ Y) (g : S' ⟶ S)
    (a : X ⟶ Y) (b : X' ⟶ Y') (r : Y ⟶ S) (s : Y' ⟶ S')
    (p : X ⟶ S) (t : X' ⟶ S')
    (ha : a ≫ r = p) (hb : b ≫ s = t)
    (hf : f ≫ a = b ≫ k) (hk : k ≫ r = s ≫ g) (hw : f ≫ p = t ≫ g)
    {M : S.Modules} {N : S'.Modules} (e : (pullback g).obj M ⟶ N)
    {L : Y.Modules} {L' : Y'.Modules} {K : X.Modules} {K' : X'.Modules}
    (u : (pullback r).obj M ⟶ L) (v : (pullback s).obj N ⟶ L')
    (q : (pullback p).obj M ⟶ K) (q' : (pullback t).obj N ⟶ K')
    (i : K ≅ (pullback a).obj L) (j : K' ≅ (pullback b).obj L')
    (hi : q = (pullbackCongr ha.symm).hom.app M ≫
      (pullbackComp a r).inv.app M ≫ (pullback a).map u ≫ i.inv)
    (hj : q' = (pullbackCongr hb.symm).hom.app N ≫
      (pullbackComp b s).inv.app N ≫ (pullback b).map v ≫ j.inv)
    (ψ : (pullback k).obj L ⟶ L')
    (hψ : (pullbackComp s g).hom.app M ≫ (pullbackCongr hk.symm).hom.app M ≫
      (pullbackComp k r).inv.app M ≫ (pullback k).map u ≫ ψ =
        (pullback s).map e ≫ v) :
    ∀ {K₀ : X'.Modules} (h : K₀ = (pullback f).obj K),
    ∃ θ : K₀ ⟶ K',
      ((pullbackComp t g).hom.app M ≫ (pullbackCongr hw.symm).hom.app M ≫
        (pullbackComp f p).inv.app M ≫ (pullback f).map q ≫ eqToHom h.symm) ≫ θ =
      (pullback t).map e ≫ q' := by
  intro K₀ h
  subst K₀
  simp only [eqToHom_refl, Category.comp_id, Category.assoc]
  let c := pullbackCompIsoOfCommSq (show CommSq f b a k from ⟨hf⟩)
  refine ⟨(pullback f).map i.hom ≫ c.hom.app L ≫ (pullback b).map ψ ≫ j.inv, ?_⟩
  have hi' : q ≫ i.hom = (pullbackCongr ha.symm).hom.app M ≫
      (pullbackComp a r).inv.app M ≫ (pullback a).map u := by
    rw [hi]
    simp only [Category.assoc, i.inv_hom_id, Category.comp_id]
  have hj' : q' ≫ j.hom = (pullbackCongr hb.symm).hom.app N ≫
      (pullbackComp b s).inv.app N ≫ (pullback b).map v := by
    rw [hj]
    simp only [Category.assoc, j.inv_hom_id, Category.comp_id]
  clear hi hj
  subst p t
  simp [pullbackCongr] at hi' hj'
  apply (cancel_mono j.hom).mp
  simp only [Category.assoc, j.inv_hom_id, Category.comp_id, hj']
  have hn := c.hom.naturality_assoc u ((pullback b).map ψ)
  simp only [Functor.comp_map] at hn
  rw [← Functor.map_comp_assoc, hi', Functor.map_comp, Category.assoc ((pullback f).map _), hn,
    ← Functor.map_comp, (pullbackComp b s).inv.naturality_assoc e, Functor.comp_map,
    ← Functor.map_comp _ ((pullback s).map e), ← hψ]
  have hcast : ∀ {d d' : X' ⟶ Y} (h : d = d'),
      (pullbackComp d r).inv.app M ≫ (pullbackCongr h).hom.app ((pullback r).obj M) =
        eqToHom (by rw [h]) ≫ (pullbackComp d' r).inv.app M := by
    intro d d' h
    subst d'
    simp [pullbackCongr]
  dsimp only [c]
  rw [pullbackCompIsoOfCommSq_hom_app]
  simp only [Functor.map_comp, Category.assoc,
    pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc,
    pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc,
    pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc,
    Iso.inv_hom_id_app_assoc]
  rw [← Category.assoc ((pullbackComp (f ≫ a) r).inv.app M), hcast]
  simp [pullbackCongr]

end HodgeAtoms.Stack
