module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LowerShriekReduction

public section

open CategoryTheory

universe w v₁ v₂ u₁ u₂

namespace HodgeAtoms

/-- A faithful functor that induces equivalences on all slices satisfies the criterion for the
lower shriek of modules along it to be exact: each comma category of the functor is a disjoint
union of categories with initial objects. -/
@[blueprint "lower_shriek_reduction_of_slice_equivalences"]
theorem nonempty_lowerShriekReduction_of_sliceEquivalences
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) [F.Faithful]
    (hF : ∀ c : C, (Over.post F : Over c ⥤ Over (F.obj c)).IsEquivalence)
    (O : Dᵒᵖ ⥤ RingCat.{w}) :
    Nonempty (Stacks.Sites.ReducedLowerShriek.Reduction.{max u₁ v₂} F O) := by
  let st : ∀ V : D, Setoid (Σ c : C, V ≅ F.obj c) := fun V =>
    { r := fun x y => ∃ φ : x.1 ≅ y.1, x.2.hom ≫ F.map φ.hom = y.2.hom
      iseqv :=
        { refl := fun x => ⟨Iso.refl _, by simp⟩
          symm := by
            rintro x y ⟨φ, h⟩
            exact ⟨φ.symm, by simp [← h]⟩
          trans := by
            rintro x y z ⟨φ, h⟩ ⟨ψ, h'⟩
            exact ⟨φ ≪≫ ψ, by simp [← h', ← h]⟩ } }
  have hlift : ∀ {V : D} (s : StructuredArrow V F),
      ∃ (x : Σ c : C, V ≅ F.obj c) (g : x.1 ⟶ s.right), x.2.hom ≫ F.map g = s.hom := by
    intro V s
    haveI := hF s.right
    let A := (Over.post F : Over s.right ⥤ Over (F.obj s.right)).objPreimage (Over.mk s.hom)
    let e : (Over.post F : Over s.right ⥤ Over (F.obj s.right)).obj A ≅ Over.mk s.hom :=
      (Over.post F : Over s.right ⥤ Over (F.obj s.right)).objObjPreimageIso (Over.mk s.hom)
    have hw : e.hom.left ≫ s.hom = F.map A.hom := Over.w e.hom
    refine ⟨⟨A.left, ((Over.forget _).mapIso e).symm⟩, A.hom, ?_⟩
    change e.inv.left ≫ F.map A.hom = s.hom
    rw [← hw, ← Category.assoc, ← Over.comp_left, e.inv_hom_id]
    exact Category.id_comp _
  choose x g hg using @hlift
  have hout : ∀ {V : D} (y : Σ c : C, V ≅ F.obj c),
      ∃ φ : (Quotient.mk (st V) y).out.1 ≅ y.1,
        (Quotient.mk (st V) y).out.2.hom ≫ F.map φ.hom = y.2.hom :=
    fun {V} y => Quotient.mk_out (s := st V) y
  choose φ hφ using @hout
  refine ⟨{
    idx := fun V => Quotient (st V)
    pt := fun {V} t => StructuredArrow.mk t.out.2.hom
    red := fun {V} s => Quotient.mk (st V) (x s)
    lift := fun {V} s => StructuredArrow.homMk ((φ (x s)).hom ≫ g s) (by
      change (Quotient.mk (st V) (x s)).out.2.hom ≫ F.map ((φ (x s)).hom ≫ g s) = s.hom
      rw [F.map_comp, ← Category.assoc, hφ, hg])
    red_eq := ?_
    hom_ext := ?_
    isIso_map := ?_ }⟩
  · intro V t s k
    have hk : t.out.2.hom ≫ F.map k.right = s.hom := StructuredArrow.w k
    rw [← Quotient.out_eq t]
    apply Quotient.sound
    haveI := hF s.right
    have hw : ((x s).2.inv ≫ t.out.2.hom) ≫ F.map k.right = F.map (g s) := by
      rw [Category.assoc, hk, Iso.inv_comp_eq]
      exact (hg s).symm
    let ψ : (Over.post F).obj (Over.mk (g s)) ≅
        (Over.post (X := s.right) F).obj (Over.mk k.right) :=
      Over.isoMk ((x s).2.symm ≪≫ t.out.2) hw
    let χ := (Over.post (X := s.right) F).preimageIso ψ
    refine ⟨(Over.forget _).mapIso χ, ?_⟩
    have hχ : F.map χ.hom.left = (x s).2.inv ≫ t.out.2.hom := by
      have h := congrArg CommaMorphism.left ((Over.post (X := s.right) F).map_preimage ψ.hom)
      exact h
    change (x s).2.hom ≫ F.map χ.hom.left = t.out.2.hom
    rw [hχ, Iso.hom_inv_id_assoc]
  · intro V t s k k'
    have hk : t.out.2.hom ≫ F.map k.right = s.hom := StructuredArrow.w k
    have hk' : t.out.2.hom ≫ F.map k'.right = s.hom := StructuredArrow.w k'
    apply StructuredArrow.hom_ext
    apply F.map_injective
    exact (cancel_epi t.out.2.hom).mp (hk.trans hk'.symm)
  · intro V t
    change IsIso (O.map t.out.2.hom.op)
    infer_instance

end HodgeAtoms
