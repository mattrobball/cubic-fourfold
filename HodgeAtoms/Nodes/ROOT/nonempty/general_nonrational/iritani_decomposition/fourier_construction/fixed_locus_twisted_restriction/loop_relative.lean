module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_target
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act.api
public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "ap(" f "," S ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op S⟩)
local notation "ob(" A "," S ")" => (St A).obj ⟨op S⟩
local notation "S₀" => Spec (CommRingCat.of ℂ)
open scoped MonObj

/-- Translation by the inverse element on a curve gives forward translation of the value. -/
theorem bigJFixed_loop_relative (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over S₀)) [ModObj T.X Y.over]
    (U : Over S₀) (g : U ⟶ T.X) {S : Scheme.{0}} (e : U.left = S)
    (a : ∀ V : Scheme.{0}, (V ⟶ S) → ob(schemeStack T.X.left,V))
    (ha : ∀ V t, (a V t).down.as = t ≫ eqToHom e.symm ≫ g.left)
    {X : SchemePresheaf.{0}} (p : X ⟶ yoneda.obj S)
    {C : Scheme.{0}} (b : X ⟶ yoneda.obj C) (f : C ⟶ pullback Y.structureMap U.hom)
    (hb : b ≫ yoneda.map ((f ≫ pullback.snd Y.structureMap U.hom) ≫ eqToHom e) = p)
    (l k : X ⟶ X) (hk : k ≫ l = 𝟙 X)
    (E : C ⟶ C) (hE : l ≫ b = b ≫ yoneda.map E)
    (hf : E ≫ f = f ≫ ((TargetPresheafAction.ofModObj T Y.over).act U g⁻¹).hom) :
    bigJFixed_prefix_translates (Y := Y) (schemeTargetAction T Y.over).choose a p
      (b ≫ yoneda.map (f ≫ pullback.fst Y.structureMap U.hom))
      (k ≫ b ≫ yoneda.map (f ≫ pullback.fst Y.structureMap U.hom)) := by
  subst S
  have h := bigJFixed_loop_target Y T U g a (by simpa using ha) p (b ≫ yoneda.map f)
    (by rw [Category.assoc,← yoneda.map_comp]; simpa using hb)
  let A := TargetPresheafAction.ofModObj T Y.over
  have hu : (A.act U g⁻¹).hom ≫ (A.act U g).hom = 𝟙 _ := by
    refine (A.act_mul U g g⁻¹).symm.trans ?_
    change (A.act U (g * g⁻¹)).hom = _
    rw [mul_inv_cancel]
    exact A.act_one U
  have he : k ≫ b ≫ yoneda.map f = b ≫ yoneda.map (f ≫ (A.act U g).hom) := by
    have h' : l ≫ b ≫ yoneda.map (f ≫ (A.act U g).hom) = b ≫ yoneda.map f := by
      erw [← Category.assoc,hE,Category.assoc,← yoneda.map_comp,← Category.assoc,hf,
        Category.assoc,hu,Category.comp_id]
    rw [← h',← Category.assoc,hk,Category.id_comp]
  have hex27 := congrArg (· ≫ yoneda.map (pullback.fst Y.structureMap U.hom)) he
  simp only [Category.assoc,yoneda.map_comp] at hex27 ⊢
  rw [hex27]
  simpa only [Category.assoc,yoneda.map_comp,A] using h
end HodgeAtoms.Stack
