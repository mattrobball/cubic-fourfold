module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_test_system
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_aut_laws
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.api

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped Bicategory CategoryTheory.Pseudofunctor.StrongTrans

namespace HodgeAtoms

open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open MonoidalCategory CartesianMonoidalCategory

open scoped MonObj

attribute [local instance] FrameTestSystem.act

set_option backward.isDefEq.respectTransparency false in
/-- A comparison at the identity point of a represented test gives a product decomposition of its comparison scheme, equivariant for the automorphism group. -/
theorem frameRepresentedTrivialization {B : SchPseudofunctor.{0}} {S A : Scheme.{0}}
    {H W : Over S} [GrpObj H] [ModObj H W]
    (e : (schemeStack S).toSchPseudofunctor ⟶ B)
    (a : ∀ T : Over S, (T ⟶ H) ≃
      ((e.app ⟨op T.left⟩).toFunctor.obj ⟨⟨T.hom⟩⟩ ≅
       (e.app ⟨op T.left⟩).toFunctor.obj ⟨⟨T.hom⟩⟩))
    (t : (schemeStack A).toSchPseudofunctor ⟶ B) (b : A ⟶ S) (π : W ⟶ Over.mk b)
    (R : FrameRepresentedTest (U := Over.mk b) e a t π)
    (l : (schemeStack S).toSchPseudofunctor.obj ⟨op A⟩)
    (m : (e.app ⟨op A⟩).toFunctor.obj l ≅ (t.app ⟨op A⟩).toFunctor.obj ⟨⟨𝟙 A⟩⟩) :
    ∃ w : H ⊗ Over.mk b ≅ W, w.hom ≫ π = snd H (Over.mk b) ∧
      @IsModHom _ _ _ _ _ _ H _ _ W (TauCeti.freeModObj H (Over.mk b)) _ w.hom := by
  obtain ⟨x,hx⟩ := (R.bij (op A)).surjective ⟨l,⟨⟨𝟙 A⟩⟩,m⟩
  have hs : x ≫ π.left = 𝟙 A := by
    have h := (R.snd (op A) x).symm.trans (congrArg (fun q => q.snd) hx)
    exact congrArg (fun q => q.down.as) h
  let σ : Over.mk b ⟶ W := Over.homMk x (by
    rw [← Over.w π, ← Category.assoc, hs]
    exact Category.id_comp _)
  have hσ : σ ≫ π = 𝟙 _ := Over.OverMorphism.ext hs
  exact frameIsoChartTrivialization (fun T : Over S => B.obj ⟨op T.left⟩)
    (fun T => (e.app ⟨op T.left⟩).toFunctor.obj ⟨⟨T.hom⟩⟩) π a
    (fun T p => (t.app ⟨op T.left⟩).toFunctor.obj ⟨⟨p.left⟩⟩) R.E R.action σ hσ

set_option backward.isDefEq.respectTransparency false in
/-- On every scheme test that lifts to the frame atlas, the comparison scheme is equivariantly the product of the automorphism group and the test. -/
theorem frameTestTrivialization
    {S : Scheme.{0}} {M : StackOver S}
    {T : Over S} [GrpObj T] {a : DmStackGroupAction (G := T) M.X M.toBase}
    {p : SmoothAtlas M.X.toSchPseudofunctor}
    (fr : EquivariantFrameClassifyingMap (M := M) a p)
    {I : Type*} {A : I → Scheme.{0}}
    {v : ∀ i, StackInGroupoids.Hom (schemeStack (A i)) M.X} {H : Grp (Over S)} :
    letI := fr.aff
    letI := fr.sm
    ∀ (F : FrameTestSystem (S := S) (X := M.X) fr.g.left (quotientAtlasMap fr.D.X (Over.mk (𝟙 S))) H A v)
      (i : I) (s : A i ⟶ p.U),
      ((p.map.app ⟨op (A i)⟩).toFunctor.obj ⟨⟨s⟩⟩ ≅
          ((v i).app ⟨op (A i)⟩).toFunctor.obj ⟨⟨𝟙 (A i)⟩⟩) →
      ∃ w : H.X ⊗ Over.mk (F.b i) ≅ F.W i, w.hom ≫ F.π i = snd H.X (Over.mk (F.b i)) ∧
        @IsModHom _ _ _ _ _ _ H.X _ _ (F.W i) (TauCeti.freeModObj H.X (Over.mk (F.b i))) _ w.hom := by
  have := fr.aff
  have := fr.sm
  intro F i s hs
  let y := quotientAtlasMap fr.D.X (Over.mk (𝟙 S))
  let z := fr.g.left
  obtain ⟨cell,-⟩ := (isTwoCartesian_swap fr.cart).exists_lift_isEquivalence
  let L := TauCeti.Stack.twoFiberProduct.lift.{1,0} z y p.map (p.map.vcomp M.toBase) cell
  let θ := (TauCeti.Stack.twoFiberProduct.liftCompFst z y p.map (p.map.vcomp M.toBase) cell).symm
  let x : (schemeStack p.U).toSchPseudofunctor.obj ⟨op (A i)⟩ := ⟨⟨s⟩⟩
  let l := (L.app ⟨op (A i)⟩).toFunctor.obj x
  let m := l.iso.symm ≪≫ (z.app ⟨op (A i)⟩).toFunctor.mapIso
    (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨op (A i)⟩)).app x).symm ≪≫ hs)
  exact frameRepresentedTrivialization y F.a ((v i).vcomp z) (F.b i) (F.π i) (F.test i) l.snd m

end HodgeAtoms
