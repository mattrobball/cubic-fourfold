module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.cech_pair_value
import TauCeti.Algebra.Category.Grp.ForgetCorepresentable

public section
open CategoryTheory Limits Opposite
namespace HodgeAtoms.Stack
universe w v u

/-- Sections of an abelian sheaf on the members of a cover give a zero
cochain. Its coboundary is characterized by second minus first on charts. -/
theorem cech_zero_lift_values
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasFiniteProducts (WithTerminal C)]
    [HasWeakSheafify J AddCommGrpCat.{w}] [HasGlobalSectionsFunctor J AddCommGrpCat.{w}]
    (F : Sheaf J AddCommGrpCat.{w}) {ι : Type w}
    (U : ι → C) (y : ∀ i, F.obj.obj (op (U i))) :
    let A := siteCechPresheaf.obj F
    let U' := WithTerminal.incl.obj ∘ U
    let K := (cechComplexFunctor U').obj A
    ∃ t : K.X 0,
      (∀ i, A.map (Pi.lift (fun _ : Fin 1 => 𝟙 (U' i))).op
        (Pi.π (fun b : Fin 1 → ι => A.obj (op (∏ᶜ fun j => U' (b j)))) (fun _ => i) t) = y i) ∧
      ∀ z : K.X 1,
        (∀ (b : Fin 2 → ι) (V : C) (f : WithTerminal.of V ⟶ ∏ᶜ fun j => U' (b j))
          (m₀ : V ⟶ U (b 0)) (m₁ : V ⟶ U (b 1)),
          f ≫ Pi.π (U' ∘ b) 0 = WithTerminal.incl.map m₀ →
          f ≫ Pi.π (U' ∘ b) 1 = WithTerminal.incl.map m₁ →
          A.map f.op (Pi.π (fun k : Fin 2 → ι => A.obj (op (∏ᶜ fun j => U' (k j)))) b z) =
            F.obj.map m₁.op (y (b 1)) - F.obj.map m₀.op (y (b 0))) →
        K.d 0 1 t = z := by
  let A := siteCechPresheaf.obj F
  let U' : ι → WithTerminal C := WithTerminal.incl.obj ∘ U
  let K := (cechComplexFunctor U').obj A
  let c : ∀ a : Fin 1 → ι, A.obj (op (∏ᶜ fun j => U' (a j))) :=
    fun a => A.map (Pi.π (fun j => U' (a j)) 0).op (y (a 0))
  let t : K.X 0 := AddCommGrpCat.uliftZMultiplesAddEquiv _
    (Pi.lift fun a => (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm (c a))
  have htπ : ∀ a : Fin 1 → ι,
      Pi.π (fun b : Fin 1 → ι => A.obj (op (∏ᶜ fun j => U' (b j)))) a t = c a := by
    intro a
    show Pi.π (fun b : Fin 1 → ι => A.obj (op (∏ᶜ fun j => U' (b j)))) a
      (AddCommGrpCat.uliftZMultiplesAddEquiv _
        (Pi.lift fun a => (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm (c a))) = c a
    erw [← AddCommGrpCat.uliftZMultiplesAddEquiv_comp]
    erw [Pi.lift_comp_π]
    erw [AddEquiv.apply_symm_apply]
  have hexv : ∀ {P : WithTerminal C} {X : C}, (P ⟶ WithTerminal.of X) →
      ∃ V : C, P = WithTerminal.of V := by
    intro P X f
    cases P with
    | of V => exact ⟨V, rfl⟩
    | star => exact (WithTerminal.false_of_from_star f).elim
  have pi_elem_ext : ∀ {β : Type w} (G : β → AddCommGrpCat.{w}) {x y : ↑(∏ᶜ G)}
      (h : ∀ b, Pi.π G b x = Pi.π G b y), x = y := by
    intro β G x y h
    apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm.injective
    refine Pi.hom_ext _ _ fun b => ?_
    apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
    rw [AddCommGrpCat.uliftZMultiplesAddEquiv_comp, AddCommGrpCat.uliftZMultiplesAddEquiv_comp,
      AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, h]
  have hpi_ext : ∀ {x x' : K.X 1}
      (h : ∀ b : Fin 2 → ι,
        Pi.π (fun k : Fin 2 → ι => A.obj (op (∏ᶜ fun j => U' (k j)))) b x =
          Pi.π (fun k : Fin 2 → ι => A.obj (op (∏ᶜ fun j => U' (k j)))) b x'), x = x' := by
    intro x x' h
    exact pi_elem_ext _ h
  refine ⟨t, ?_, ?_⟩
  · intro i
    rw [htπ]
    have hcomp : Pi.lift (fun _ : Fin 1 => 𝟙 (U' i)) ≫
        Pi.π (fun j => U' ((fun _ : Fin 1 => i) j)) 0 = 𝟙 (U' i) := by
      erw [Pi.lift_comp_π]
    show A.map (Pi.lift (fun _ : Fin 1 => 𝟙 (U' i))).op
        (A.map (Pi.π (fun j => U' ((fun _ : Fin 1 => i) j)) 0).op (y i)) = y i
    erw [← Functor.map_comp_apply, ← op_comp, hcomp]
    simp
    rfl
  · intro z hz
    apply hpi_ext
    intro b
    have hdt : Pi.π (fun k : Fin 2 → ι => A.obj (op (∏ᶜ fun j => U' (k j)))) b (K.d 0 1 t) =
        A.map (Pi.π (U' ∘ b) 1).op (y (b 1)) - A.map (Pi.π (U' ∘ b) 0).op (y (b 0)) := by
      have key := ConcreteCategory.congr_hom
        (TauCeti.CategoryTheory.cechComplexFunctor_obj_d_comp_π U' A 0 b) t
      rw [Fin.sum_univ_two] at key
      have hzsmul : ∀ (n : ℤ) {G G' : AddCommGrpCat.{w}} (f : G ⟶ G') (x : G),
          (n • f) x = n • f x := by
        intro n G G' f x
        suffices h : (n • f).hom x = n • f.hom x by exact h
        rw [AddCommGrpCat.hom_zsmul, AddMonoidHom.zsmul_apply]
      have hface : ∀ m : Fin 2,
          A.map (Pi.lift fun x : Fin 1 => Pi.π (fun j => U' (b j)) (m.succAbove x)).op
              (Pi.π (fun a : Fin 1 → ι => A.obj (op (∏ᶜ fun j => U' (a j))))
                (b ∘ m.succAbove) t) =
            A.map (Pi.π (U' ∘ b) (m.succAbove 0)).op (y (b (m.succAbove 0))) := by
        intro m
        rw [htπ]
        show A.map _ (A.map (Pi.π (fun j => U' ((b ∘ m.succAbove) j)) 0).op
            (y (b (m.succAbove 0)))) = _
        erw [← Functor.map_comp_apply, ← op_comp]
        congr 1
        erw [Pi.lift_comp_π]
        rfl
      erw [AddCommGrpCat.hom_add_apply, hzsmul, hzsmul, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply, hface 0, hface 1] at key
      have e := ConcreteCategory.comp_apply (K.d 0 1)
        (Pi.π (fun k : Fin 2 → ι => A.obj (op (∏ᶜ fun j => U' (k j)))) b) t
      have key2 := e.symm.trans key
      erw [key2]
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
      rw [show ((0 : Fin 2).succAbove 0) = 1 from rfl, show ((1 : Fin 2).succAbove 0) = 0 from rfl]
      abel
    obtain ⟨V, hV⟩ := hexv (P := ∏ᶜ fun j => U' (b j)) (X := U (b 0))
      (Pi.π (fun j => U' (b j)) 0)
    let chart : WithTerminal.of V ⟶ ∏ᶜ fun j => U' (b j) := eqToHom hV.symm
    have hz' := hz b V chart
      (WithTerminal.down (chart ≫ Pi.π (fun j => U' (b j)) 0))
      (WithTerminal.down (chart ≫ Pi.π (fun j => U' (b j)) 1))
      rfl rfl
    apply (ConcreteCategory.bijective_of_isIso (A.map chart.op)).1
    rw [hz', hdt, map_sub]
    congr 1 <;> erw [← Functor.map_comp_apply, ← op_comp] <;> rfl

end HodgeAtoms.Stack
