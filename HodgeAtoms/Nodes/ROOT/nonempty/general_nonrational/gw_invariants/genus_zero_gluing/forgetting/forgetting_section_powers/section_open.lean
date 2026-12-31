module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.representable_open_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.common_open
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.section_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.marked_open

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A contraction over a retraction identifies an open of the old family
with an open in the pullback of the new family along the section, compatibly
with a surviving marking, given fibrewise image and arrow tests. -/
theorem commonOpen_of_section_contraction {M N C D : StackInGroupoids.{0}}
    (s : M.toSchPseudofunctor ⟶ N.toSchPseudofunctor)
    (q : N.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (p : C.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (d : D.toSchPseudofunctor ⟶ N.toSchPseudofunctor)
    (R : D.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
    (a : M.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
    (b : N.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (h : s ≫ q ≅ 𝟙 _) (hd : b ≫ d ≅ 𝟙 _)
    (hp : R ≫ p ≅ d ≫ q) (hb : b ≫ R ≅ q ≫ a)
    (faith : ∀ T : Scheme.{0}, (q.app ⟨op T⟩).toFunctor.Faithful)
    (O : ∀ T : Scheme.{0}, C.toSchPseudofunctor.obj ⟨op T⟩ → T.Opens)
    (inv : ∀ T x y, (x ≅ y) → O T x = O T y)
    (nat : ∀ (T V : Scheme.{0}) (g : V ⟶ T) x,
      O V ((C.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) = g ⁻¹ᵁ O T x)
    (mem : ∀ T x, O T ((a.app ⟨op T⟩).toFunctor.obj x) = ⊤)
    (surj : ∀ T x, O T x = ⊤ → ∃ y : D.toSchPseudofunctor.obj ⟨op T⟩,
      (s.app ⟨op T⟩).toFunctor.essImage ((d.app ⟨op T⟩).toFunctor.obj y) ∧
      Nonempty ((R.app ⟨op T⟩).toFunctor.obj y ≅ x))
    (arrows : ∀ T x y,
      (s.app ⟨op T⟩).toFunctor.essImage ((d.app ⟨op T⟩).toFunctor.obj x) →
      (s.app ⟨op T⟩).toFunctor.essImage ((d.app ⟨op T⟩).toFunctor.obj y) →
      O T ((R.app ⟨op T⟩).toFunctor.obj x) = ⊤ →
      O T ((R.app ⟨op T⟩).toFunctor.obj y) = ⊤ →
      Function.Bijective (fun u : x ⟶ y => (R.app ⟨op T⟩).toFunctor.map u)) :
    let P := twoFibreProductStack (X := M) (Y := N) (Z := D) s d
    let π : P.toSchPseudofunctor ⟶ M.toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.fst.{1,0} s d
    let g : P.toSchPseudofunctor ⟶ D.toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.snd.{1,0} s d
    ∃ (A : StackInGroupoids.{0}) (u : A.toSchPseudofunctor ⟶ P.toSchPseudofunctor)
      (v : A.toSchPseudofunctor ⟶ C.toSchPseudofunctor) (t : M.toSchPseudofunctor ⟶ A.toSchPseudofunctor),
      representableOpenImmersion P.toSchPseudofunctor A.toSchPseudofunctor u ∧
      representableOpenImmersion C.toSchPseudofunctor A.toSchPseudofunctor v ∧
      Nonempty (v ≫ p ≅ u ≫ π) ∧ Nonempty (t ≫ v ≅ a) ∧ Nonempty ((t ≫ u) ≫ g ≅ s ≫ b) := by
  intro P π g
  let I := 𝟙 M.toSchPseudofunctor
  let cell : I ≫ s ≅ (s ≫ b) ≫ d :=
    (λ_ s) ≪≫ (ρ_ s).symm ≪≫ whiskerLeftIso s hd.symm ≪≫ (α_ s b d).symm
  let l : M.toSchPseudofunctor ⟶ P.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.lift s d I (s ≫ b) cell
  let snd : l ≫ g ≅ s ≫ b := TauCeti.Stack.twoFiberProduct.liftCompSnd s d I (s ≫ b) cell
  let f : P.toSchPseudofunctor ⟶ C.toSchPseudofunctor := g ≫ R
  let mark : l ≫ f ≅ a :=
    (α_ l g R).symm ≪≫ whiskerRightIso snd R ≪≫ α_ s b R ≪≫ whiskerLeftIso s hb ≪≫
      (α_ s q a).symm ≪≫ whiskerRightIso h a ≪≫ λ_ a
  let base : f ≫ p ≅ π :=
    α_ g R p ≪≫ whiskerLeftIso g hp ≪≫ (α_ g d q).symm ≪≫
      whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso s d).symm q ≪≫
      α_ π s q ≪≫ whiskerLeftIso π h ≪≫ ρ_ π
  have lift (T : Scheme.{0}) (x : C.toSchPseudofunctor.obj ⟨op T⟩) (hx : O T x = ⊤) :
      (f.app ⟨op T⟩).toFunctor.essImage x := by
    obtain ⟨y,⟨z,⟨e⟩⟩,hy⟩ := surj T x hx
    exact ⟨⟨z,y,e⟩,hy⟩
  have bij (T : Scheme.{0}) (x y : P.toSchPseudofunctor.obj ⟨op T⟩)
      (hx : O T ((f.app ⟨op T⟩).toFunctor.obj x) = ⊤)
      (hy : O T ((f.app ⟨op T⟩).toFunctor.obj y) = ⊤) :
      Function.Bijective (fun u : x ⟶ y => (f.app ⟨op T⟩).toFunctor.map u) := by
    have := faith T
    have ret : (s.app ⟨op T⟩).toFunctor ⋙ (q.app ⟨op T⟩).toFunctor ≅
        𝟭 (M.toSchPseudofunctor.obj ⟨op T⟩) :=
      Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp h ⟨op T⟩)
    exact twoFiberProduct_section_arrow (s.app ⟨op T⟩).toFunctor (q.app ⟨op T⟩).toFunctor
      (d.app ⟨op T⟩).toFunctor (R.app ⟨op T⟩).toFunctor ret x y
      (arrows T x.snd y.snd ⟨x.fst,⟨x.iso⟩⟩ ⟨y.fst,⟨y.iso⟩⟩ hx hy)
  exact commonOpen_of_marked_map (M := M) (P := P) (C := C) (D := D)
    π g p a (s ≫ b) l f base mark snd O inv nat mem lift bij

end HodgeAtoms.Stack
