module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.variables.api
import StacksFrontier.CategoryTheory.Adjunction.UniversalArrowTransport

public section
open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open PresheafCotangent
universe w
variable {D : Type w} [SmallCategory D] {J : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B C : Sheaf J CommRingCat.{w}}

set_option backward.isDefEq.respectTransparency false in
/-- A comparison carrying the differential generators to the same generators
with changed augmentation has invertible transpose under scalar extension. -/
theorem ringMapVariableAdjoint (a : A ⟶ B) (b : B ⟶ C)
    {F : SheafOfModules.{w} (ringCatSheaf B) ⥤ SheafOfModules.{w} (ringCatSheaf C)}
    {G : SheafOfModules.{w} (ringCatSheaf C) ⥤ SheafOfModules.{w} (ringCatSheaf B)}
    (adj : F ⊣ G) :
    let flatB := SheafOfModules.toSheaf (ringCatSheaf B) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let flatC := SheafOfModules.toSheaf (ringCatSheaf C) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let S := presheafCotangentAugmentedStages a.hom ⋙
      Over.map (Under.homMk b.hom rfl : Under.mk a.hom ⟶ Under.mk (a.hom ≫ b.hom))
    let Sh := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf C).obj)
    let η := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf C).obj)).unit
    let P := cotangentSimplicialModuleOfSheafMap a
    let Q := (S ⋙ augmentedDifferentials (a.hom ≫ b.hom)) ⋙ Sh
    ∀ (e : G ⋙ flatB ≅ flatC) (κ : P ⟶ Q ⋙ G),
      (∀ (n : ℕ) (V : D) (x : (S.obj (op (SimplexCategory.mk n))).left.right.obj (op V)),
        let i := op (SimplexCategory.mk n)
        (e.hom.app (Q.obj i)).hom.app (op V)
          ((κ.app i).val.app (op V) (cotangentSheafGenerator a n V x)) =
        (η.app (augmentedModule (S.obj i))).app (op V) (generator (S.obj i) (op V) x)) →
      IsIso (((adj.whiskerRight _).homEquiv P Q).symm κ) := by
  intro flatB flatC S Sh η P Q e κ hk
  let l := ((adj.whiskerRight _).homEquiv P Q).symm κ
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ l ?_
  intro Δ
  obtain ⟨⟨n⟩⟩ := Δ
  let i := op (SimplexCategory.mk n)
  let u : P.obj i ⟶ G.obj (Q.obj i) := κ.app i
  change IsIso ((adj.homEquiv (P.obj i) (Q.obj i)).symm u)
  apply Stacks.CategoryTheory.Adjunction.isIso_homEquiv_symm_of_bijective adj u
  intro M
  obtain ⟨c, hc⟩ := cotangentVariableDifferentials a n (G.obj M)
  obtain ⟨d, hd⟩ := towerFirstVariableDifferentials a b n (S.obj i) M (𝟙 _) (by infer_instance)
    (Category.id_comp _) (Category.comp_id _)
  let j := (sheafToPresheaf _ _).mapIso (e.app M)
  let E := c.trans (Iso.homCongr (Iso.refl _) j)
  have hu : (fun f : Q.obj i ⟶ M => u ≫ G.map f) = d.trans E.symm := by
    funext f
    apply E.injective
    refine Eq.trans ?_ (E.apply_symm_apply (d f)).symm
    apply NatTrans.ext
    funext W
    obtain ⟨V⟩ := W
    apply ConcreteCategory.hom_ext
    intro x
    let z := cotangentSheafGenerator a n V (MvPolynomial.X x)
    refine (congrArg ((e.hom.app M).hom.app (op V)) (hc (u ≫ G.map f) V x)).trans ?_
    refine Eq.trans ?_ (hd f V x).symm
    have h := congrArg (fun p => p.hom.app (op V) (u.val.app (op V) z)) (e.hom.naturality f)
    exact h.trans (congrArg (f.val.app (op V)) (hk n V (MvPolynomial.X x)))
  rw [hu]
  exact (d.trans E.symm).bijective
end HodgeAtoms.Stack
