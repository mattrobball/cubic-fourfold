module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map_gen
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.mixed_quotient_chart_ff.lift.api
import all HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.mixed_quotient_chart_ff

public section

open CategoryTheory Limits Opposite AlgebraicGeometry HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms


set_option backward.isDefEq.respectTransparency false

open TauCeti.Stack.twoFiberProduct (fst snd iso lift)

/-- Descend the prescribed arrow from the normalized gluing to an arbitrary
witness whose change of gluing is a fibrewise equivalence. -/
theorem mixedWitnessTorsorMap_liftArrow {F B K : SchPseudofunctor.{0}}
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
      (ψ : W ⋙ R ⟶ (Functor.const _).obj t)
      (e : (snd.{1,0} q c ≫ c) ≅ (snd.{1,0} q c ≫ c)),
    let L := lift.{1,0} q c (fst.{1,0} q c) (snd.{1,0} q c) (iso.{1,0} q c ≪≫ e)
    ∀ (V : Scheme.{0}) [((L.app ⟨op V⟩).toFunctor).IsEquivalence]
      (_ : ∀ z, ρ.app ⟨V,(L.app ⟨op V⟩).toFunctor.obj z⟩ = ψ.app ⟨V,z⟩)
      (x y : (TauCeti.Stack.twoFiberProduct.{1,0} q c).obj ⟨op V⟩)
      (m : W.obj ⟨V,x⟩ ⟶ W.obj ⟨V,y⟩) (g : x.snd ⟶ y.snd),
      Function.Injective (fun k : (q.app ⟨op V⟩).toFunctor.obj x.fst ⟶
          (c.app ⟨op V⟩).toFunctor.obj y.snd =>
        σH.map ((Pseudofunctor.CoGrothendieck.ι K V).map k) ≫ r.app ⟨V,y.snd⟩) →
      π.map (R.map m) ≫ χ.hom.app ⟨V,y.fst⟩ = χ.hom.app ⟨V,x.fst⟩ →
      R.map m ≫ ψ.app ⟨V,y⟩ = ψ.app ⟨V,x⟩ →
      ∃! k : x ⟶ y, k.snd = g ∧ W.map ((Pseudofunctor.CoGrothendieck.ι _ V).map k) = m := by
  intro q c D T _ _ σ M u E R v t r ρ W _ _ π χ ψ e L V _ he x y m g hinj hm hψ
  let A := (L.app ⟨op V⟩).toFunctor
  have hρ : R.map m ≫ ρ.app ⟨V,A.obj y⟩ = ρ.app ⟨V,A.obj x⟩ := by
    erw [he, he]
    exact hψ
  obtain ⟨k,hk,hu⟩ := mixedCanonicalTorsorMap_liftArrow σH q c σ M u E R v t r
    π χ V (A.obj x) (A.obj y) m g hinj hm hρ
  have eq (f : x ⟶ y) :
      W.map ((Pseudofunctor.CoGrothendieck.ι _ V).map f) =
        W.map ((Pseudofunctor.CoGrothendieck.ι _ V).map (A.map f)) := by
    change (σ ⋙ E).map ((map (fst.{1,0} q c)).map ((Pseudofunctor.CoGrothendieck.ι _ V).map f)) =
      (σ ⋙ E).map ((map (fst.{1,0} q c)).map ((Pseudofunctor.CoGrothendieck.ι _ V).map (A.map f)))
    erw [coGroth_map_ι]
  obtain ⟨l,hl⟩ := A.map_surjective k
  refine ⟨l, ⟨?_, ?_⟩, ?_⟩
  · exact (congrArg Limits.CategoricalPullback.Hom.snd hl).trans hk.1
  · exact (eq l).trans (by rw [hl]; exact hk.2)
  · intro d hd
    apply A.map_injective
    exact (hu _ ⟨hd.1, (eq d).symm.trans hd.2⟩).trans hl.symm

end HodgeAtoms
