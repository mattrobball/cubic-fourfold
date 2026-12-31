module
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack_for_fpqc_singleton
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_descent_zariski_cover_torsor_stack_effective_descent.open_cover.transport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.trivial_quotient_atlas.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.arrows

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory
open TauCeti.AlgebraicGeometry CartesianMonoidalCategory
open scoped MonObj
open HodgeAtoms.Stack.QuotientStack

namespace HodgeAtoms.Stack.CotangentLocal

variable {U : Scheme.{0}} {A C T : Over U} [GrpObj A] [ModObj A C]
  [hsm : Smooth A.hom] [haf : IsAffineHom A.hom]
include hsm in
set_option backward.isDefEq.respectTransparency false in
theorem quotientSlice_marked_descent {E : Over U} (p : E ⟶ T)
    (c : E ⟶ C)
    (r : ∀ {W : Over U} (i j : W ⟶ E), i ≫ p = j ≫ p → (W ⟶ A))
    (hr : ∀ {W : Over U} (i j : W ⟶ E) (h), i ≫ c = r i j h • (j ≫ c))
    (hn : ∀ {W V : Over U} (k : V ⟶ W) (i j : W ⟶ E) (h h'),
      r (k ≫ i) (k ≫ j) h' = k ≫ r i j h)
    (hc : ∀ {W : Over U} (i j k : W ⟶ E) (h g l),
      r i j h * r j k g = r i k l) :
    ∃ D : (quotientSlice A C).DescentData (fun _ : Unit => p),
      let x := D.obj ()
      letI := x.act
      ∃ (s : E ⟶ x.E) (hs : s ≫ x.π = 𝟙 E), s ≫ x.eps = c ∧
      ∀ {W : Over U} (i j : W ⟶ E) (h : i ≫ p = j ≫ p),
        pullback.lift (i ≫ s) (𝟙 W) (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp]; rfl) ≫
          (D.hom (i₁ := ()) (i₂ := ()) (j ≫ p) i j h rfl).u ≫ pullback.fst x.π j =
          r i j h • (j ≫ s) := by
  let x := trivialQuotientStackObjAt A C E c
  letI := x.act
  let s : E ⟶ x.E := TauCeti.freeModι A E
  have hs : s ≫ x.π = 𝟙 E := (freeModι_trivialQuotientStackObjAt A C E c).1
  have he : s ≫ x.eps = c := (freeModι_trivialQuotientStackObjAt A C E c).2
  let X {W : Over U} (i : W ⟶ E) := pullbackObj i x
  let σ {W : Over U} (i : W ⟶ E) : W ⟶ (X i).E :=
    pullback.lift (i ≫ s) (𝟙 W) (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
  have hσ {W : Over U} (i : W ⟶ E) : σ i ≫ (X i).π = 𝟙 W := pullback.lift_snd _ _ _
  have hπ {W : Over U} (i : W ⟶ E) : σ i ≫ pullback.fst x.π i = i ≫ s := pullback.lift_fst _ _ _
  have hc' {W : Over U} (i : W ⟶ E) : σ i ≫ (X i).eps = i ≫ c := by
    change σ i ≫ pullback.fst x.π i ≫ x.eps = _
    rw [← Category.assoc, hπ, Category.assoc, he]
  have ht {W : Over U} (i j : W ⟶ E) (h : i ≫ p = j ≫ p) :
      letI := (X j).act
      ∃ f : X i ⟶ X j, σ i ≫ f.u = r i j h • σ j := by
    letI := (X j).act
    letI : IsModHom A (X j).eps := (X j).isEquivariant
    have hp : (r i j h • σ j) ≫ (X j).π = 𝟙 W := by
      rw [Hom.smul_def, Category.assoc, (X j).isTorsor.actOver, lift_snd_assoc, hσ]
    have he' : σ i ≫ (X i).eps = (r i j h • σ j) ≫ (X j).eps := by
      rw [IsModHom.map_smul, hc', hc', hr i j h]
    exact ⟨(quotientStackObjIsoOfSections _ _ _ (hσ i) _ hp he').hom,
      quotientStackObjIsoOfSections_hom_u_section _ _ _ (hσ i) _ hp he'⟩
  let d {W : Over U} (i j : W ⟶ E) (h) := (ht i j h).choose
  have hd {W : Over U} (i j : W ⟶ E) (h) :
      letI := (X j).act
      σ i ≫ (d i j h).u = r i j h • σ j := (ht i j h).choose_spec
  have hf {W : Over U} (i j : W ⟶ E) (h) :
      σ i ≫ (d i j h).u ≫ pullback.fst x.π j = r i j h • (j ≫ s) := by
    letI : ModObj A (pullback x.π j) := (X j).act
    haveI : IsModHom A (pullback.fst x.π j) := by
      refine ⟨?_⟩
      change pullbackSMul x.π j x.isTorsor.actOver ≫ pullback.fst _ _ = _
      exact pullback.lift_fst _ _ _
    rw [← Category.assoc, hd i j h, IsModHom.map_smul, hπ]
  let D : (quotientSlice A C).DescentData (fun _ : Unit => p) := {
    obj := fun _ => x
    hom := fun _ _ _ _ i j hi hj => d i j (hi.trans hj.symm)
    hom_self := by
      intro W q a i hi
      apply quotientStackHom_ext_of_section (σ i) (hσ i)
      have h : r i i rfl = 1 := mul_left_cancel ((hc i i i rfl rfl rfl).trans (mul_one _).symm)
      letI := (X i).act
      change σ i ≫ (d i i rfl).u = σ i ≫ 𝟙 _
      rw [hd i i rfl, h, one_smul, Category.comp_id]
    hom_comp := by
      intro W q a b c i j k hi hj hk
      let e := hi.trans hj.symm
      let f := hj.trans hk.symm
      let g := hi.trans hk.symm
      letI := (X j).act
      letI := (X k).act
      letI : IsModHom A (d j k f).u := (d j k f).equivariant
      apply quotientStackHom_ext_of_section (σ i) (hσ i)
      change σ i ≫ (d i j e).u ≫ (d j k f).u = σ i ≫ (d i k g).u
      rw [← Category.assoc, hd i j e, IsModHom.map_smul, hd j k f,
        ← mul_smul, hc i j k e f g, hd i k g]
    pullHom_hom := by
      intro V W k q q' hq a b i j hi hj ki kj eki ekj
      subst ki kj
      let e := hi.trans hj.symm
      have g : (k ≫ i) ≫ p = (k ≫ j) ≫ p := by rw [Category.assoc, e, Category.assoc]
      let f := Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := quotientSlice A C)
        (f₁ := i) (f₂ := j) (M₁ := x) (M₂ := x) (d i j e) k (k ≫ i) (k ≫ j) rfl rfl
      apply quotientStackHom_ext_of_section (σ (k ≫ i)) (hσ _)
      change σ (k ≫ i) ≫ f.u = σ (k ≫ i) ≫ (d (k ≫ i) (k ≫ j) g).u
      apply (IsPullback.of_hasPullback x.π (k ≫ j)).hom_ext
      · let m := pullback.map x.π (k ≫ i) x.π i (𝟙 x.E) k (𝟙 E) (by simp) (by simp)
        have hm : σ (k ≫ i) ≫ m = k ≫ σ i := by
          apply (IsPullback.of_hasPullback x.π i).hom_ext <;> simp [σ, m]
        have w : f.u ≫ pullback.fst x.π (k ≫ j) = m ≫ (d i j e).u ≫ pullback.fst x.π j :=
          quotientSlice_pullHom_u_fst x x k (d i j e)
        rw [Category.assoc, w, ← Category.assoc, hm, Category.assoc, hf i j e,
          Category.assoc, hf _ _ g, hn k i j e g, ModObj.comp_smul, Category.assoc]
      · exact (Category.assoc _ _ _).trans ((congrArg (σ (k ≫ i) ≫ ·)
          (f.overT.trans (d _ _ g).overT.symm)).trans (Category.assoc _ _ _).symm) }
  exact ⟨D, s, hs, he, fun i j h => hf i j h⟩

end HodgeAtoms.Stack.CotangentLocal
