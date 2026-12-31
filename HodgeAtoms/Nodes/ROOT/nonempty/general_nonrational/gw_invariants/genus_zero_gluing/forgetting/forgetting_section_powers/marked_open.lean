module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.representable_open_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.common_open
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Restrict a marked comparison to its common open and retain the
projection and both marking identifications. -/
theorem commonOpen_of_marked_map {M P C D : StackInGroupoids.{0}}
    (π : P.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (g : P.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (p : C.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (a : M.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
    (w : M.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (l : M.toSchPseudofunctor ⟶ P.toSchPseudofunctor)
    (f : P.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
    (base : f ≫ p ≅ π) (mark : l ≫ f ≅ a) (snd : l ≫ g ≅ w)
    (O : ∀ T : Scheme.{0}, C.toSchPseudofunctor.obj ⟨op T⟩ → T.Opens)
    (inv : ∀ T x y, (x ≅ y) → O T x = O T y)
    (nat : ∀ (T V : Scheme.{0}) (g : V ⟶ T) x,
      O V ((C.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) = g ⁻¹ᵁ O T x)
    (mem : ∀ T x, O T ((a.app ⟨op T⟩).toFunctor.obj x) = ⊤)
    (lift : ∀ T x, O T x = ⊤ → (f.app ⟨op T⟩).toFunctor.essImage x)
    (bij : ∀ T x y, O T ((f.app ⟨op T⟩).toFunctor.obj x) = ⊤ →
      O T ((f.app ⟨op T⟩).toFunctor.obj y) = ⊤ →
      Function.Bijective (fun u : x ⟶ y => (f.app ⟨op T⟩).toFunctor.map u)) :
    ∃ (A : StackInGroupoids.{0}) (u : A.toSchPseudofunctor ⟶ P.toSchPseudofunctor)
      (v : A.toSchPseudofunctor ⟶ C.toSchPseudofunctor) (t : M.toSchPseudofunctor ⟶ A.toSchPseudofunctor),
      representableOpenImmersion P.toSchPseudofunctor A.toSchPseudofunctor u ∧
      representableOpenImmersion C.toSchPseudofunctor A.toSchPseudofunctor v ∧
      Nonempty (v ≫ p ≅ u ≫ π) ∧ Nonempty (t ≫ v ≅ a) ∧ Nonempty ((t ≫ u) ≫ g ≅ w) := by
  have inside (T : Scheme.{0}) (x : M.toSchPseudofunctor.obj ⟨op T⟩) :
      O T (((l ≫ f).app ⟨op T⟩).toFunctor.obj x) = ⊤ :=
    (inv T _ _ ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp mark ⟨op T⟩)).app x)).trans (mem T x)
  obtain ⟨A,u,t,hu,hv,⟨e⟩⟩ := commonOpen_of_contraction (M := M) (P := P) (B := C)
    f l O inv nat inside lift bij
  let j : A.toSchPseudofunctor ⟶ P.toSchPseudofunctor := u
  let m : M.toSchPseudofunctor ⟶ A.toSchPseudofunctor := t
  have ej : m ≫ j ≅ l := e
  refine ⟨A,j,j ≫ f,m,hu,hv,?_,?_,?_⟩
  · exact ⟨α_ j f p ≪≫ whiskerLeftIso j base⟩
  · exact ⟨(α_ m j f).symm ≪≫ whiskerRightIso ej f ≪≫ mark⟩
  · exact ⟨whiskerRightIso ej g ≪≫ snd⟩

end HodgeAtoms.Stack
