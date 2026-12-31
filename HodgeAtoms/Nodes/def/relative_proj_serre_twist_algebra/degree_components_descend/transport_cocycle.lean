module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.relative_gluing_datum.library_chart_compat
public import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.base_restriction_iso
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic

public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

/-- Coherence of inverse images of modules along composites, used to move a descended module
along a morphism `φ : X' ⟶ X` whose composites with the charts `cᵢ'`, `cⱼ'` of `X'` are the charts
`cᵢ`, `cⱼ` of `X`: the canonical identifications of `t^* cⱼ'^* φ^* N` and `cᵢ^* N` agree. -/
theorem pullbackComp_transport_coherence {P Q X' X : Scheme.{u}} (t : P ⟶ Q) (cj' : Q ⟶ X')
    (ci' : P ⟶ X') (φ : X' ⟶ X) (cj : Q ⟶ X) (ci : P ⟶ X) (hcj : cj' ≫ φ = cj)
    (hci : ci' ≫ φ = ci) (w' : t ≫ cj' = ci') (w : t ≫ cj = ci) (N₀ : X.Modules)
    {Z : Q.Modules} (g : (Scheme.Modules.pullback cj).obj N₀ ⟶ Z) :
    (Scheme.Modules.pullbackCongr w'.symm).hom.app ((Scheme.Modules.pullback φ).obj N₀) ≫
      (Scheme.Modules.pullbackComp t cj').inv.app ((Scheme.Modules.pullback φ).obj N₀) ≫
      (Scheme.Modules.pullback t).map ((Scheme.Modules.pullbackComp cj' φ).hom.app N₀ ≫
        (Scheme.Modules.pullbackCongr hcj).hom.app N₀ ≫ g) =
    (Scheme.Modules.pullbackComp ci' φ).hom.app N₀ ≫
      (Scheme.Modules.pullbackCongr hci).hom.app N₀ ≫
      (Scheme.Modules.pullbackCongr w.symm).hom.app N₀ ≫
      (Scheme.Modules.pullbackComp t cj).inv.app N₀ ≫ (Scheme.Modules.pullback t).map g := by
  subst hci hcj w'
  rw [Functor.map_comp, Functor.map_comp,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc]
  simp [Scheme.Modules.pullbackCongr]

/-- Transport of descent data along a morphism of schemes `φ : L ⟶ G`. Let `P i` be schemes
indexed by a category, with transition morphisms `t f : P i ⟶ P j` and two compatible families
of charts `c i : P i ⟶ G`, `c' i : P i ⟶ L` with `c' i ≫ φ = c i`. If a module `N₀` on `G` with
identifications `a₀ i : cᵢ^* N₀ ≅ M i` satisfies the cocycle condition against isomorphisms
`e f : (t f)^* M j ≅ M i`, then so does `φ^* N₀` with the identifications
`c'ᵢ^* φ^* N₀ ≅ cᵢ^* N₀ ≅ M i`. -/
theorem descentData_transport {I : Type*} [Category I] {P : I → Scheme.{u}} {L G : Scheme.{u}}
    (t : ∀ {i j : I}, (i ⟶ j) → (P i ⟶ P j))
    (c : ∀ i, P i ⟶ G) (c' : ∀ i, P i ⟶ L) (φ : L ⟶ G)
    (hc : ∀ i, c' i ≫ φ = c i)
    (w : ∀ {i j : I} (f : i ⟶ j), t f ≫ c j = c i)
    (w' : ∀ {i j : I} (f : i ⟶ j), t f ≫ c' j = c' i)
    (M : ∀ i, (P i).Modules)
    (e : ∀ {i j : I} (f : i ⟶ j), (Scheme.Modules.pullback (t f)).obj (M j) ≅ M i)
    (N₀ : G.Modules) (a₀ : ∀ i, (Scheme.Modules.pullback (c i)).obj N₀ ≅ M i)
    (h₀ : ∀ {i j : I} (f : i ⟶ j),
      (Scheme.Modules.pullbackCongr (w f).symm).hom.app N₀ ≫
        (Scheme.Modules.pullbackComp (t f) (c j)).inv.app N₀ ≫
        (Scheme.Modules.pullback (t f)).map (a₀ j).hom ≫ (e f).hom = (a₀ i).hom)
    {i j : I} (f : i ⟶ j) :
    (Scheme.Modules.pullbackCongr (w' f).symm).hom.app ((Scheme.Modules.pullback φ).obj N₀) ≫
      (Scheme.Modules.pullbackComp (t f) (c' j)).inv.app ((Scheme.Modules.pullback φ).obj N₀) ≫
      (Scheme.Modules.pullback (t f)).map ((Scheme.Modules.pullbackComp (c' j) φ).app N₀ ≪≫
        (Scheme.Modules.pullbackCongr (hc j)).app N₀ ≪≫ a₀ j).hom ≫ (e f).hom =
    ((Scheme.Modules.pullbackComp (c' i) φ).app N₀ ≪≫
        (Scheme.Modules.pullbackCongr (hc i)).app N₀ ≪≫ a₀ i).hom := by
  simp only [Iso.trans_hom, Iso.app_hom]
  have key := pullbackComp_transport_coherence (t f) (c' j) (c' i) φ (c j) (c i) (hc j) (hc i)
    (w' f) (w f) N₀ (a₀ j).hom
  rw [reassoc_of% key, h₀ f]


end HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

end
