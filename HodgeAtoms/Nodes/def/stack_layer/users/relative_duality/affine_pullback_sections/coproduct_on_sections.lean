module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import StacksFrontier.CategoryTheory.Sites.Cohomology.LocalQuasiIso
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ConstantRingBridge

/-!
# Coproducts of copies of a sheaf of modules, checked on sections

A family of maps `n i : H ⟶ N` of sheaves of modules exhibits `N` as the coproduct of copies of `H`
as soon as, over enough objects, every section of `N` is a unique finite sum of sections
`n i (x i)`.
-/

public section

open CategoryTheory Limits Opposite

namespace HodgeAtoms

universe v

/-- A family of maps `n i : H ⟶ N` is a coproduct cocone if its image under a right adjoint
factors through the coproduct there by a map whose adjoint is an isomorphism, and the counit at `H`
is an isomorphism. -/
private theorem isIso_sigmaDesc_of_adjunction {A B : Type*} [Category* A] [Category* B]
    {F : A ⥤ B} {G : B ⥤ A} (adj : F ⊣ G) {I : Type*} (H N : B) (n : I → (H ⟶ N))
    [HasCoproduct fun _ : I => H] [HasCoproduct fun _ : I => G.obj H]
    [IsIso (adj.counit.app H)]
    (hw : IsIso ((adj.homEquiv _ N).symm (Sigma.desc fun i => G.map (n i)))) :
    IsIso (Sigma.desc n) := by
  have hG : ∀ {K : B} (k : H ⟶ K), (adj.homEquiv (G.obj H) K).symm (G.map k) =
      adj.counit.app H ≫ k := fun k => by
    rw [adj.homEquiv_counit]
    exact adj.counit_naturality k
  have hs : ∀ {K : B} (k : I → (H ⟶ K)) (i : I),
      F.map (Sigma.ι (fun _ : I => G.obj H) i) ≫
        (adj.homEquiv _ K).symm (Sigma.desc fun i => G.map (k i)) =
      adj.counit.app H ≫ k i := fun k i => by
    rw [← adj.homEquiv_naturality_left_symm, Sigma.ι_desc, hG]
  let w := (adj.homEquiv _ N).symm (Sigma.desc fun i => G.map (n i))
  let v := (adj.homEquiv _ (∐ fun _ : I => H)).symm
    (Sigma.desc fun i => G.map (Sigma.ι (fun _ : I => H) i))
  have hvw : v ≫ Sigma.desc n = w := by
    refine (adj.homEquiv_naturality_right_symm _ _).symm.trans ?_
    refine congrArg (adj.homEquiv _ N).symm (Sigma.hom_ext _ _ fun i => ?_)
    rw [Sigma.ι_desc_assoc, Sigma.ι_desc, ← G.map_comp, Sigma.ι_desc]
  refine ⟨inv w ≫ v, Sigma.hom_ext _ _ fun i => ?_, ?_⟩
  · refine (cancel_epi (adj.counit.app H)).mp ?_
    rw [Sigma.ι_desc_assoc, ← Category.assoc, ← hs n i, Category.assoc,
      IsIso.hom_inv_id_assoc w v, hs, Category.comp_id]
  · rw [Category.assoc, hvw, IsIso.inv_hom_id]

/-- Finitely supported functions are a coproduct of copies of an abelian group. -/
private noncomputable def finsuppCofanIsColimit (I : Type v) (A : AddCommGrpCat.{v}) :
    IsColimit (Cofan.mk (AddCommGrpCat.of (I →₀ A))
      fun i : I => AddCommGrpCat.ofHom (Finsupp.singleAddHom (M := A) i)) := by
  classical
  refine Cofan.IsColimit.mk _
    (fun c => AddCommGrpCat.ofHom (Finsupp.liftAddHom fun i => (c.inj i).hom)) ?_ ?_
  · intro c i
    ext x
    exact Finsupp.liftAddHom_apply_single (fun i => (c.inj i).hom) i x
  · intro c m hm
    refine AddCommGrpCat.hom_ext (Finsupp.addHom_ext fun i y => ?_)
    refine (ConcreteCategory.congr_hom (hm i) y).trans ?_
    exact (Finsupp.liftAddHom_apply_single (fun i => (c.inj i).hom) i y).symm

variable {C : Type v} [SmallCategory C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{v}}

/-- The value over an object of the map out of a coproduct of presheaves of modules is an
isomorphism when every section of the target is a unique finite sum of values of the
components. -/
private theorem isIso_presheaf_desc_app {I : Type v} (H N : PresheafOfModules.{v} R.obj)
    (n : I → (H ⟶ N)) (V : C)
    (hb : Function.Bijective (fun m : I →₀ H.obj (op V) => m.sum fun i x => (n i).app (op V) x)) :
    IsIso (((PresheafOfModules.toPresheaf R.obj).map (Sigma.desc n)).app (op V)) := by
  let ev : PresheafOfModules.{v} R.obj ⥤ AddCommGrpCat.{v} :=
    PresheafOfModules.toPresheaf R.obj ⋙ (evaluation _ _).obj (op V)
  have hc := isColimitCofanMkObjOfIsColimit ev (fun _ : I => H) _
    (coproductIsCoproduct fun _ : I => H)
  let e := (finsuppCofanIsColimit I (ev.obj H)).coconePointUniqueUpToIso hc
  have he : ∀ i : I, AddCommGrpCat.ofHom (Finsupp.singleAddHom (M := ev.obj H) i) ≫ e.hom =
      ev.map (Sigma.ι (fun _ : I => H) i) := fun i =>
    (finsuppCofanIsColimit I (ev.obj H)).comp_coconePointUniqueUpToIso_hom hc ⟨i⟩
  have hcomp : ∀ m : I →₀ H.obj (op V), (e.hom ≫ ev.map (Sigma.desc n)) m =
      m.sum fun i x => (n i).app (op V) x := by
    intro m
    have h1 : (e.hom ≫ ev.map (Sigma.desc n)).hom =
        Finsupp.liftAddHom fun i => (ev.map (n i)).hom := by
      refine Finsupp.addHom_ext fun i y => ?_
      refine Eq.trans ?_ (Finsupp.liftAddHom_apply_single (fun i => (ev.map (n i)).hom) i y).symm
      have h2 : AddCommGrpCat.ofHom (Finsupp.singleAddHom (M := ev.obj H) i) ≫
          e.hom ≫ ev.map (Sigma.desc n) = ev.map (n i) := by
        rw [← Category.assoc, he, ← ev.map_comp, Sigma.ι_desc]
      exact ConcreteCategory.congr_hom h2 y
    exact DFunLike.congr_fun h1 m
  have hiso : IsIso (e.hom ≫ ev.map (Sigma.desc n)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      ((congrArg Function.Bijective (funext hcomp)).mpr hb)
  exact IsIso.of_isIso_comp_left e.hom (ev.map (Sigma.desc n))

/-- A family of maps `n i : H ⟶ N` of sheaves of modules, all from the same sheaf `H`, exhibits
`N` as the coproduct of copies of `H` if, over each object of a class that covers the site, every
section of `N` is a unique finite sum of terms `n i (x i)` with `x i` a section of `H`. -/
@[blueprint "sheaf_modules_coproduct_checked_on_sections"]
theorem isIso_sigmaDesc_of_sections [HasSheafify J AddCommGrpCat.{v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{v}] {I : Type v} (H N : SheafOfModules.{v} R)
    (n : I → (H ⟶ N)) [HasCoproduct fun _ : I => H] {𝒲 : C → Prop}
    (h𝒲 : Stacks.Sites.CoversByProperty 𝒲 J)
    (hb : ∀ V, 𝒲 V → Function.Bijective
      (fun m : I →₀ H.val.obj (op V) => m.sum fun i x => (n i).val.app (op V) x)) :
    IsIso (Sigma.desc n) := by
  let G := SheafOfModules.forget.{v} R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)
  let adj : PresheafOfModules.sheafification (𝟙 R.obj) ⊣ G :=
    PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)
  have hcounit : ∀ K : SheafOfModules.{v} R, IsIso (adj.counit.app K) := fun K =>
    inferInstanceAs (IsIso
      ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app K))
  let u : (∐ fun _ : I => G.obj H) ⟶ G.obj N := Sigma.desc fun i => G.map (n i)
  have happ : ∀ V, 𝒲 V → IsIso (((PresheafOfModules.toPresheaf R.obj).map u).app (op V)) :=
    fun V hV => isIso_presheaf_desc_app (G.obj H) (G.obj N) (fun i => G.map (n i)) V (hb V hV)
  have hinj := Stacks.Sites.isLocallyInjective_of_isIso_app h𝒲
    ((PresheafOfModules.toPresheaf R.obj).map u) happ
  have hsurj := Stacks.Sites.isLocallySurjective_of_isIso_app h𝒲
    ((PresheafOfModules.toPresheaf R.obj).map u) happ
  have hsh : IsIso ((PresheafOfModules.sheafification (𝟙 R.obj)).map u) :=
    Stacks.PresheafOfModules.isIso_sheafification_map (𝟙 R.obj) u
  refine isIso_sigmaDesc_of_adjunction adj H N n ?_
  rw [adj.homEquiv_counit]
  exact IsIso.comp_isIso' hsh (hcounit N)

end HodgeAtoms
