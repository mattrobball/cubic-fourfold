module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map_gen
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.mixed_quotient_chart_ff
import all HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.mixed_quotient_chart_ff

public section

open CategoryTheory Opposite AlgebraicGeometry HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms


set_option backward.isDefEq.respectTransparency false

/-- A quotient arrow over a fixed test which respects the canonical torsor
maps satisfies the gluing equation for the prescribed arrow on the base. -/
theorem mixedCanonicalGluing {F B K : SchPseudofunctor.{0}}
    {Z : Type*} [Category* Z] (σH : K.CoGrothendieck ⥤ Z) :
    ∀ (q : F ⟶ K) (c : B ⟶ K) {D T : Type*} [Category* D] [Category* T]
      (σ : F.CoGrothendieck ⥤ D)
      (M : D ⥤ Z) (u : σ ⋙ M ≅ map q ⋙ σH)
      (E : D ⥤ T) (R : T ⥤ Z) (v : E ⋙ R ≅ M)
      (t : Z)
      (r : map c ⋙ σH ⟶ (Functor.const _).obj t),
    let ρ := mixedCanonicalTorsorMapGen q c σ σH M u.hom E R v.hom t r
    ∀ (V : Scheme.{0}) (x y : (TauCeti.Stack.twoFiberProduct.{1,0} q c).obj ⟨op V⟩)
      (f : x.fst ⟶ y.fst) (g : x.snd ⟶ y.snd),
      Function.Injective (fun k : (q.app ⟨op V⟩).toFunctor.obj x.fst ⟶
          (c.app ⟨op V⟩).toFunctor.obj y.snd =>
        σH.map ((Pseudofunctor.CoGrothendieck.ι K V).map k) ≫ r.app ⟨V,y.snd⟩) →
      R.map (E.map (σ.map ((Pseudofunctor.CoGrothendieck.ι F V).map f))) ≫ ρ.app ⟨V,y⟩ = ρ.app ⟨V,x⟩ →
      (q.app ⟨op V⟩).toFunctor.map f ≫ y.iso.hom =
        x.iso.hom ≫ (c.app ⟨op V⟩).toFunctor.map g := by
  intro q c D T _ _ σ M u E R v t r ρ V x y f g hc h
  let a := (Pseudofunctor.CoGrothendieck.ι F V).map f
  let b := (Pseudofunctor.CoGrothendieck.ι B V).map g
  let p := (Pseudofunctor.CoGrothendieck.ι K V).map x.iso.hom
  let l := (Pseudofunctor.CoGrothendieck.ι K V).map y.iso.hom
  have hu : M.map (σ.map a) ≫ u.hom.app _ = u.hom.app _ ≫ σH.map ((map q).map a) :=
    u.hom.naturality a
  have hv : R.map (E.map (σ.map a)) ≫ v.hom.app _ =
      v.hom.app _ ≫ M.map (σ.map a) := v.hom.naturality (σ.map a)
  have hr : σH.map ((map c).map b) ≫ r.app _ = r.app _ :=
    (r.naturality b).trans (Category.comp_id _)
  have eq : σH.map ((map q).map a ≫ l) ≫ r.app ⟨V,y.snd⟩ =
      σH.map (p ≫ (map c).map b) ≫ r.app ⟨V,y.snd⟩ := by
    apply (cancel_epi (u.hom.app ⟨V,x.fst⟩)).mp
    apply (cancel_epi (v.hom.app (σ.obj ⟨V,x.fst⟩))).mp
    erw [σH.map_comp, σH.map_comp, Category.assoc, Category.assoc, hr,
      ← Category.assoc (u.hom.app _), ← hu, Category.assoc,
      ← Category.assoc (v.hom.app _), ← hv, Category.assoc]
    unfold ρ at h
    rw [mixedCanonicalTorsorMapGen_app, mixedCanonicalTorsorMapGen_app] at h
    exact h
  unfold a b p l at eq
  erw [coGroth_map_ι, coGroth_map_ι, ← (Pseudofunctor.CoGrothendieck.ι K V).map_comp,
    ← (Pseudofunctor.CoGrothendieck.ι K V).map_comp] at eq
  exact hc eq

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms

/-- The cancellation hypothesis of the gluing comparison holds for a
map of torsors to the chosen torsor of a good pair. -/
theorem mixedTorsorVerticalInjective {S : Scheme.{0}} (G : Grp (Over S)) [IsAffineHom G.X.hom] :
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let K := sliceExtension H
    let σH := sliceExtensionTotalComparison H
    ∀ (V : Scheme.{0}) (x y : K.obj ⟨op V⟩) (t : H.CoGrothendieck)
      (r : σH.obj ⟨V,y⟩ ⟶ t),
      Function.Injective (fun k : x ⟶ y =>
        σH.map ((Pseudofunctor.CoGrothendieck.ι K V).map k) ≫ r) := by
  intro H K σH V x y t r f g h
  obtain ⟨hinj, hbase⟩ := sliceExtensionTotalComparison_props H
  apply coGroth_ι_faithful V
  apply hinj
  exact torsor_eq_of_comp_eq_and_base_eq G _ _ r (hbase V f g) h

end HodgeAtoms
