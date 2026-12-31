module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.representable_open_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.open_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.open_substack
import HodgeAtoms.Nodes.def.stack_layer.strong_trans_lift_of_fully_faithful

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
universe u

/-- A contraction which is fibrewise an equivalence over a natural open
gives a common neighbourhood of any section mapping into that open. -/
theorem commonOpen_of_contraction {M P B : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom P B) (s : StackInGroupoids.Hom M P)
    (O : ∀ T : Scheme.{u}, B.toSchPseudofunctor.obj ⟨op T⟩ → T.Opens)
    (iso : ∀ T x y, (x ≅ y) → O T x = O T y)
    (pull : ∀ (T V : Scheme.{u}) (g : V ⟶ T) x,
      O V ((B.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) = g ⁻¹ᵁ O T x)
    (contains : ∀ T x, O T (((s.vcomp f).app ⟨op T⟩).toFunctor.obj x) = ⊤)
    (surj : ∀ T x, O T x = ⊤ → (f.app ⟨op T⟩).toFunctor.essImage x)
    (arrows : ∀ T x y, O T ((f.app ⟨op T⟩).toFunctor.obj x) = ⊤ →
      O T ((f.app ⟨op T⟩).toFunctor.obj y) = ⊤ →
      Function.Bijective (fun e : x ⟶ y => (f.app ⟨op T⟩).toFunctor.map e)) :
    ∃ (A : StackInGroupoids.{u}) (u₁ : StackInGroupoids.Hom A P)
      (t : StackInGroupoids.Hom M A),
      representableOpenImmersion P.toSchPseudofunctor A.toSchPseudofunctor u₁ ∧
      representableOpenImmersion B.toSchPseudofunctor A.toSchPseudofunctor (u₁.vcomp f) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := M.toSchPseudofunctor) (G := P.toSchPseudofunctor)) (t.vcomp u₁) s) := by
  let U := fun (T : Scheme.{u}) (x : P.toSchPseudofunctor.obj ⟨op T⟩) =>
    O T ((f.app ⟨op T⟩).toFunctor.obj x)
  have inv : ∀ T x y, (x ≅ y) → U T x = U T y :=
    fun T _ _ e => iso T _ _ ((f.app ⟨op T⟩).toFunctor.mapIso e)
  have nat : ∀ (T V : Scheme.{u}) (g : V ⟶ T) x,
      U V ((P.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) = g ⁻¹ᵁ U T x := by
    intro T V g x
    apply Eq.trans _ (pull T V g ((f.app ⟨op T⟩).toFunctor.obj x))
    apply iso
    exact (Cat.Hom.toNatIso (f.naturality g.op.toLoc)).app x
  obtain ⟨A,j,hj,full,faithful,image⟩ := exists_open_substack_of_natural_opens P U inv nat
  have ff : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, (j.app a).toFunctor.FullyFaithful := by
    rintro ⟨⟨T⟩⟩
    have := full T
    have := faithful T
    exact Functor.FullyFaithful.ofFullyFaithful _
  have lift : ∀ (a : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : M.toSchPseudofunctor.obj a),
      (j.app a).toFunctor.essImage ((s.app a).toFunctor.obj x) := by
    rintro ⟨⟨T⟩⟩ x
    exact (image T _).mpr (contains T x)
  obtain ⟨t,et⟩ := HodgeAtoms.exists_strongTrans_lift_of_fullyFaithful.{u,u+1,u,u+1}
    (F := M.toSchPseudofunctor) (G := A.toSchPseudofunctor) (H := P.toSchPseudofunctor)
    s j ff lift
  have mem (T : Scheme.{u}) (x : A.toSchPseudofunctor.obj ⟨op T⟩) :
      U T ((j.app ⟨op T⟩).toFunctor.obj x) = ⊤ :=
    (image T _).mp ⟨x,⟨Iso.refl _⟩⟩
  have bij (T : Scheme.{u}) (x y : A.toSchPseudofunctor.obj ⟨op T⟩) :
      Function.Bijective (fun e : x ⟶ y => ((j.vcomp f).app ⟨op T⟩).toFunctor.map e) := by
    have := full T
    have := faithful T
    exact (arrows T _ _ (mem T x) (mem T y)).comp
      (show Function.Bijective (fun e : x ⟶ y => (j.app ⟨op T⟩).toFunctor.map e) from
        ⟨(j.app ⟨op T⟩).toFunctor.map_injective, (j.app ⟨op T⟩).toFunctor.map_surjective⟩)
  refine ⟨A,j,t,hj,representableOpenImmersion_of_open_essential_image (j.vcomp f)
    (fun T => ⟨fun {x y} => (bij T x y).2⟩)
    (fun T => ⟨fun {x y} => (bij T x y).1⟩) ?_,et⟩
  intro T x
  refine ⟨O T x, fun V g => ?_⟩
  let z := (B.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x
  have hz : O V z = ⊤ ↔ Set.range g ⊆ O T x := by
    unfold z
    rw [pull, ← top_le_iff]
    constructor
    · rintro h _ ⟨v,rfl⟩
      exact h (show v ∈ (⊤ : V.Opens) from trivial)
    · exact fun h v _ => h ⟨v,rfl⟩
  rw [← hz]
  constructor
  · rintro ⟨y,⟨e⟩⟩
    exact (iso V _ _ e).symm.trans (mem V y)
  · intro h
    obtain ⟨y,⟨e⟩⟩ := surj V z h
    obtain ⟨a,⟨d⟩⟩ := (image V y).mpr ((iso V _ _ e).trans h)
    exact ⟨a,⟨(f.app ⟨op V⟩).toFunctor.mapIso d ≪≫ e⟩⟩

end HodgeAtoms.Stack
