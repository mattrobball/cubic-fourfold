module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
public import Mathlib.AlgebraicGeometry.Pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Points of represented presheaves along a jointly surjective family

For a family of morphisms of schemes `f i : Y i ⟶ S` that is jointly surjective on underlying
points, every point of the represented presheaf `h_S` lifts to a point of some `h_{Y i}`.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- If morphisms of schemes `f i : Y i ⟶ S` are jointly surjective on underlying points, then
every point of the represented presheaf `h_S` is the image of a point of some `h_{Y i}`. -/
theorem exists_points_lift_of_jointly_surjective {S : Scheme.{u}} {ι : Type*}
    {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ S) (hf : ∀ s : S, ∃ i, ∃ y : Y i, f i y = s)
    (x : Points (yoneda.obj S)) :
    ∃ i, ∃ y : Points (yoneda.obj (Y i)), Points.map (yoneda.map (f i)) y = x := by
  induction x using Points.ind with
  | _ p =>
  obtain ⟨Sx, hSx, xv⟩ := p
  let g : Sx ⟶ S := xv
  obtain ⟨K, hK, ⟨e⟩⟩ := (IsSpecOfField.iff Sx).1 hSx
  let : Field K := hK.toField
  obtain ⟨s₀⟩ : Nonempty (Spec K) := inferInstanceAs (Nonempty (PrimeSpectrum K))
  obtain ⟨i, y, hy⟩ := hf (g (e.inv s₀))
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f i) (g := g) y (e.inv s₀) hy
  let ι := (pullback (f i) g).fromSpecResidueField z
  have hL : IsSpecOfField (Spec ((pullback (f i) g).residueField z)) :=
    IsSpecOfField.ofSpec _ (Field.toIsField _)
  refine ⟨i, Points.mk ⟨_, hL, ι ≫ pullback.fst (f i) g⟩, ?_⟩
  rw [Points.map_mk]
  refine Points.sound ⟨_, hL, 𝟙 _, ι ≫ pullback.snd (f i) g, ?_⟩
  change 𝟙 _ ≫ (ι ≫ pullback.fst (f i) g) ≫ f i = (ι ≫ pullback.snd (f i) g) ≫ g
  simp only [Category.id_comp, Category.assoc, pullback.condition]

/-- If every point of the represented presheaf `h_S` is the image of a point of some `h_{Y i}`
along morphisms of schemes `f i : Y i ⟶ S`, then the `f i` are jointly surjective on underlying
points. -/
theorem jointly_surjective_of_points_lift {S : Scheme.{u}} {ι : Type*} {Y : ι → Scheme.{u}}
    (f : ∀ i, Y i ⟶ S)
    (hcov : ∀ x : Points (yoneda.obj S), ∃ i, ∃ y : Points (yoneda.obj (Y i)),
      Points.map (yoneda.map (f i)) y = x) (s : S) :
    ∃ i, ∃ y : Y i, f i y = s := by
  have hspec_nonempty : ∀ {L : Scheme.{u}}, IsSpecOfField L → Nonempty L ∧ Subsingleton L := by
    intro L hL
    obtain ⟨K, hK, ⟨e⟩⟩ := (IsSpecOfField.iff L).1 hL
    let : Field K := hK.toField
    have : Nonempty (Spec K) := inferInstanceAs (Nonempty (PrimeSpectrum K))
    have : Subsingleton (Spec K) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
    have hinv : ∀ z : L, e.inv (e.hom z) = z := fun z => by
      change (e.hom ≫ e.inv) z = z; rw [e.hom_inv_id]; rfl
    exact ⟨⟨e.inv (Classical.arbitrary _)⟩,
      ⟨fun a b => hinv a ▸ hinv b ▸ congrArg e.inv (Subsingleton.elim _ _)⟩⟩
  let ptVal : FieldPoint (yoneda.obj S) → S := fun a =>
    let fa : a.S ⟶ S := a.x
    fa ((hspec_nonempty a.isSpecOfField).1.some)
  have ptVal_rel : ∀ a b : FieldPoint (yoneda.obj S), Points.Rel a b → ptVal a = ptVal b := by
    rintro a b ⟨L, hL, i, j, hij⟩
    let fa : a.S ⟶ S := a.x
    let fb : b.S ⟶ S := b.x
    have l0 : L := (hspec_nonempty hL).1.some
    have ha : i l0 = (hspec_nonempty a.isSpecOfField).1.some :=
      (hspec_nonempty a.isSpecOfField).2.elim _ _
    have hb : j l0 = (hspec_nonempty b.isSpecOfField).1.some :=
      (hspec_nonempty b.isSpecOfField).2.elim _ _
    have hcomp : i ≫ fa = j ≫ fb := hij
    calc ptVal a = fa (i l0) := congrArg fa ha.symm
      _ = (i ≫ fa) l0 := rfl
      _ = (j ≫ fb) l0 := congrArg (fun m : L ⟶ S => m l0) hcomp
      _ = fb (j l0) := rfl
      _ = ptVal b := congrArg fb hb
  let ptMap : Points (yoneda.obj S) → S := Points.lift ptVal ptVal_rel
  have hLs : IsSpecOfField (Spec (S.residueField s)) :=
    IsSpecOfField.ofSpec (S.residueField s) (Field.toIsField _)
  let xs : Points (yoneda.obj S) := Points.mk ⟨Spec (S.residueField s), hLs, S.fromSpecResidueField s⟩
  obtain ⟨i, y, hy⟩ := hcov xs
  obtain ⟨ay, rfl⟩ := Points.exists_rep y
  rw [Points.map_mk] at hy
  have hpt := congrArg ptMap hy
  dsimp only [ptMap] at hpt
  rw [Points.lift_mk, Points.lift_mk] at hpt
  have hrs : ptVal ⟨Spec (S.residueField s), hLs, S.fromSpecResidueField s⟩ = s := by
    have hmem : S.fromSpecResidueField s ((hspec_nonempty hLs).1.some) ∈
        Set.range (S.fromSpecResidueField s) := ⟨_, rfl⟩
    rw [Scheme.range_fromSpecResidueField, Set.mem_singleton_iff] at hmem
    exact hmem
  let fay : ay.S ⟶ Y i := ay.x
  refine ⟨i, fay ((hspec_nonempty ay.isSpecOfField).1.some), ?_⟩
  exact hpt.trans hrs

end HodgeAtoms.Stack
