module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map_gen
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.mixed_quotient_chart_ff.api
import all HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.mixed_quotient_chart_ff

public section

open CategoryTheory Limits Opposite AlgebraicGeometry HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms


set_option backward.isDefEq.respectTransparency false

/-- Lift the prescribed quotient arrow to the mixed fibre product, retaining
both its value in the total presentation and its base component. -/
theorem mixedCanonicalTorsorMap_liftArrow {F B K : SchPseudofunctor.{0}}
    {Z : Type*} [Category* Z] (σH : K.CoGrothendieck ⥤ Z) :
    ∀ (q : F ⟶ K) (c : B ⟶ K) {D T : Type*} [Category* D] [Category* T]
      (σ : F.CoGrothendieck ⥤ D)
      (M : D ⥤ Z) (u : σ ⋙ M ≅ map q ⋙ σH)
      (E : D ⥤ T) (R : T ⥤ Z) (v : E ⋙ R ≅ M)
      (t : Z)
      (r : map c ⋙ σH ⟶ (Functor.const _).obj t),
    let ρ := mixedCanonicalTorsorMapGen q c σ σH M u.hom E R v.hom t r
    let W := map (TauCeti.Stack.twoFiberProduct.fst.{1,0} q c) ⋙ σ ⋙ E
    ∀ [(σ ⋙ E).Full] [(σ ⋙ E).Faithful] (π : Z ⥤ Scheme.{0})
      (χ : (σ ⋙ E) ⋙ R ⋙ π ≅ Pseudofunctor.CoGrothendieck.forget F)
      (V : Scheme.{0}) (x y : (TauCeti.Stack.twoFiberProduct.{1,0} q c).obj ⟨op V⟩)
      (m : W.obj ⟨V,x⟩ ⟶ W.obj ⟨V,y⟩) (g : x.snd ⟶ y.snd),
      Function.Injective (fun k : (q.app ⟨op V⟩).toFunctor.obj x.fst ⟶
          (c.app ⟨op V⟩).toFunctor.obj y.snd =>
        σH.map ((Pseudofunctor.CoGrothendieck.ι K V).map k) ≫ r.app ⟨V,y.snd⟩) →
      π.map (R.map m) ≫ χ.hom.app ⟨V,y.fst⟩ = χ.hom.app ⟨V,x.fst⟩ →
      R.map m ≫ ρ.app ⟨V,y⟩ = ρ.app ⟨V,x⟩ →
      ∃! k : x ⟶ y, k.snd = g ∧ W.map ((Pseudofunctor.CoGrothendieck.ι _ V).map k) = m := by
  intro q c D T _ _ σ M u E R v t r ρ W _ _ π χ V x y m g hinj hm hρ
  let L := σ ⋙ E
  let a : F.CoGrothendieck := ⟨V,x.fst⟩
  let b : F.CoGrothendieck := ⟨V,y.fst⟩
  obtain ⟨l,hl⟩ := L.map_surjective (X := a) (Y := b) m
  have hb : l.base = 𝟙 V := by
    apply (cancel_epi (χ.hom.app a)).mp
    have h : π.map (R.map (L.map l)) ≫ χ.hom.app b = χ.hom.app a ≫ l.base :=
      χ.hom.naturality l
    rw [hl] at h
    exact h.symm.trans (hm.trans (Category.comp_id _).symm)
  obtain ⟨f,hf⟩ := exists_coGroth_eq_ι_of_base_id l hb
  rw [hf] at hl
  have hw := mixedCanonicalGluing σH q c σ M u E R v t r V x y f g hinj
    ((congrArg (fun n => R.map n ≫ ρ.app ⟨V,y⟩) hl).trans hρ)
  have eq (k : x ⟶ y) : W.map ((Pseudofunctor.CoGrothendieck.ι _ V).map k) =
      L.map ((Pseudofunctor.CoGrothendieck.ι F V).map k.fst) :=
    congrArg L.map (coGroth_map_ι (TauCeti.Stack.twoFiberProduct.fst.{1,0} q c) V k)
  let k : x ⟶ y := { fst := f, snd := g, w := hw }
  refine ⟨k, ⟨rfl, (eq k).trans hl⟩, ?_⟩
  intro k' hk
  apply CategoricalPullback.Hom.ext
  · apply coGroth_ι_faithful V
    apply L.map_injective
    exact (eq k').symm.trans (hk.2.trans hl.symm)
  · exact hk.1

end HodgeAtoms
