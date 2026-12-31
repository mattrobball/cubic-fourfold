module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_class
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_natural
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_rep
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.scheme_change
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_preserves_sums_space_rep_chart_pair
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_comparison
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_test_naturality.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_comparison.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_quotient_aut
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import Mathlib.Tactic.Choose

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory CategoryTheory.Pseudofunctor.StrongTrans

namespace HodgeAtoms

open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open MonoidalCategory CartesianMonoidalCategory

open scoped MonObj

set_option backward.isDefEq.respectTransparency false in
/-- A family of comparison schemes for tests of a classifying map, with affine projections, common automorphism group, point descriptions and structure maps compatible with comparisons. -/
structure FrameTestSystem
    {S : Scheme.{0}} {X : StackInGroupoids.{0}} {B : SchPseudofunctor.{0}}
    (z : X.toSchPseudofunctor ⟶ B) (e : (schemeStack S).toSchPseudofunctor ⟶ B)
    (H : Grp (Over S)) {I : Type*} (A : I → Scheme.{0})
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (A i)) X) where
  a : ∀ T : Over S, (T ⟶ H.X) ≃
      ((e.app ⟨op T.left⟩).toFunctor.obj ⟨⟨T.hom⟩⟩ ≅
       (e.app ⟨op T.left⟩).toFunctor.obj ⟨⟨T.hom⟩⟩)
  b : ∀ i, A i ⟶ S
  W : I → Over S
  π : ∀ i, W i ⟶ Over.mk (b i)
  aff : ∀ i, IsAffineHom (π i).left
  [act : ∀ i, ModObj H.X (W i)]
  test : ∀ i, FrameRepresentedTest e a ((v i).vcomp z) (π i)
  base : ∀ i j (k : A i ⟶ A j),
    ((((v i).vcomp z).app ⟨op (A i)⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩ ⟶
     (((v j).vcomp z).app ⟨op (A i)⟩).toFunctor.obj ⟨⟨𝟙 _ ≫ k⟩⟩) →
    k ≫ b j = b i

attribute [local instance] FrameTestSystem.act

set_option backward.isDefEq.respectTransparency false in
/-- Every family of scheme tests of an equivariantly classified atlas admits simultaneous comparison schemes, with representations of the pullbacks of the atlas itself. -/
theorem frameTestSystemExists
    {S : Scheme.{0}} {M : StackOver S}
    {T : Over S} [GrpObj T] {a : DmStackGroupAction (G := T) M.X M.toBase}
    {p : SmoothAtlas M.X.toSchPseudofunctor}
    (fr : EquivariantFrameClassifyingMap (M := M) a p)
    {I : Type*} (A : I → Scheme.{0})
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (A i)) M.X) :
    letI := fr.aff
    letI := fr.sm
    ∃ (H : Grp (Over S)) (_aff : IsAffineHom H.X.hom)
      (_ : FrameTestSystem fr.g.left (quotientAtlasMap fr.D.X (Over.mk (𝟙 S))) H A v),
      ∀ i, Nonempty (SpaceRep p.map (v i)) := by
  have := fr.aff
  have := fr.sm
  let y := quotientAtlasMap fr.D.X (Over.mk (𝟙 S))
  let z := fr.g.left
  obtain ⟨H,hH,α,hα,ho,hμ⟩ := frameQuotientAutomorphisms fr.D.X
  choose b₀ Q R e D j₀ hr hj₀ ha using fun i => frameAtlasTestTorsor fr (v i)
  let b (i : I) := SliceExtension.g ((((v i).vcomp z).app ⟨op (A i)⟩).toFunctor.obj ⟨⟨𝟙 (A i)⟩⟩)
  let W (i : I) := Over.mk ((Q i).π.left ≫ b i)
  let π (i : I) : W i ⟶ Over.mk (b i) := Over.homMk (Q i).π.left rfl
  choose act htest using fun i =>
    frameRepresentedTestExists (U := Over.mk (b i)) (W := W i) y α ((v i).vcomp z) (π i) hα ho hμ (R i) (e i).symm
      (hr i) (fun _ x => frameQuotientProjection fr.D.X ((v i).vcomp z) x)
  refine ⟨H,hH,⟨α,b,W,π,ha,fun i => (htest i).some,?_⟩,fun i => ⟨D i⟩⟩
  intro i j k g
  have h := HodgeAtoms.Stack.SliceExtension.g_eq_of_hom
    (F := quotientSlice fr.D.X (Over.mk (𝟙 S))) g
  have h' := h.trans (frameQuotientPointBase fr.D.X ((v j).vcomp z) (𝟙 _ ≫ k))
  rw [Category.id_comp] at h'
  exact h'.symm

variable {S : Scheme.{0}} {X : StackInGroupoids.{0}} {B : SchPseudofunctor.{0}}
    {z : X.toSchPseudofunctor ⟶ B} {e : (schemeStack S).toSchPseudofunctor ⟶ B}
    {H : Grp (Over S)} {I : Type*} {A : I → Scheme.{0}}
    {v : ∀ i, StackInGroupoids.Hom (schemeStack (A i)) X}
    (D : FrameTestSystem z e H A v)

set_option backward.isDefEq.respectTransparency false in
/-- A comparison over a map of scheme tests induces an equivariant cartesian change of their represented fibres with point formula given by the comparison. -/
theorem frameTestPostcomp
    (i j : I) (k : A i ⟶ A j)
    (α : (show (schemeStack (A i)).toSchPseudofunctor ⟶ B from (v i).vcomp z) ≅ ofPresheafHom (yoneda.map k) ≫ (v j).vcomp z) :
    ∃ (l : Over.mk (D.b i) ⟶ Over.mk (D.b j)) (_ : l.left = k)
      (f : D.W i ⟶ D.W j) (hf : f ≫ D.π j = D.π i ≫ l),
      IsPullback f (D.π i) (D.π j) l ∧ IsModHom H.X f ∧
      ∀ T (p : T ⟶ Over.mk (D.b i)) (x : {x : T ⟶ D.W i // x ≫ D.π i = p}),
        ((D.test j).E T (p ≫ l) ⟨x.val ≫ f, by rw [Category.assoc,hf,← Category.assoc,x.property]⟩).hom ≍
          ((D.test i).E T p x).hom ≫ (frameTestCell _ _ k α p.left).hom := by
  let l : Over.mk (D.b i) ⟶ Over.mk (D.b j) :=
    Over.homMk k (D.base i j k (frameTestCell _ _ k α (𝟙 _)).hom)
  obtain ⟨f,hf,hp,hm,hc⟩ := frameRepresentedChange e D.a _ _ (D.test i) _ _ (D.test j) l
    (fun _ p => frameTestCell _ _ k α p.left)
    (fun g p q h => frameTestNaturality _ _ k α g.left p.left q.left
      (congrArg CommaMorphism.left h))
  exact ⟨l,rfl,f,hf,hp,hm,fun T p x => (congrArg Iso.hom (hc T p x)).heq⟩

end HodgeAtoms
