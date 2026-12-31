module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_slice
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option quotPrecheck false
variable {S : Scheme.{0}} {H : Grp (Over S)} {X : FppfSliceStack S}
local notation "π" => (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H))).toPseudofunctor
local notation "D" => (Over.forget S).op.toPseudofunctor
local notation "A" => (trivialCoherentAction (yonedaGrp.obj H) X.val).action
local notation "M" => Pseudofunctor.CoGrothendieck.map
local notation "C" => Stack.markedCurveTotalMap

/-- A pointed inclusion in split charts identifies the quotient lines
if it lifts thickenings at the mark and intertwines all chart arrows. -/
theorem bigJFixed_cap_marked {Z : StackInGroupoids.{0}} {n m : ℕ}
    (p : A ⟶ (π).comp ((D).comp Z.toSchPseudofunctor))
    (i : Fin n) (j : Fin m)
    (a : Z.toSchPseudofunctor ⟶ markedCurveStack n)
    (b : Z.toSchPseudofunctor ⟶ markedCurveStack m)
    {L₁ L₂ : StackFiniteLocallyFreeModule Z}
    (h₁ : IsMarkedCotangentRepresentationAlong i a L₁)
    (h₂ : IsMarkedCotangentRepresentationAlong j b L₂) :
    let J := bigJFixed_label_atlas (X := X) (H := H) (Y := Z.toSchPseudofunctor) p
    (∀ x : Z.toSchPseudofunctor.CoGrothendieck,
      ∃ (y : X.val.CoGrothendieck) (f : J.obj y ⟶ x),
        Flat f.base ∧ LocallyOfFinitePresentation f.base ∧ Surjective f.base) →

    let F := fun x : X.val.CoGrothendieck => familyOf (n := n) (T := x.base.left) ((M a).obj (J.obj x)).fiber
    let G := fun x : X.val.CoGrothendieck => familyOf (n := m) (T := x.base.left) ((M b).obj (J.obj x)).fiber
    ∀ (P : ∀ x : X.val.CoGrothendieck, PointedPrestableFamily x.base.left n)
      (Q : ∀ x : X.val.CoGrothendieck, PointedPrestableFamily x.base.left m)
      (e : ∀ x, (F x).space.left.obj ≅ yoneda.obj (P x).total)
      (d : ∀ x, (G x).space.left.obj ≅ yoneda.obj (Q x).total)
      (h : ∀ x, (P x).total ⟶ (Q x).total),
    (∀ x, (e x).hom ≫ yoneda.map (P x).toBase = (F x).space.hom.hom) →
    (∀ x, (d x).hom ≫ yoneda.map (Q x).toBase = (G x).space.hom.hom) →
    (∀ x, ((F x).marking i).hom ≫ (e x).hom = yoneda.map ((P x).marking i)) →
    (∀ x, ((G x).marking j).hom ≫ (d x).hom = yoneda.map ((Q x).marking j)) →
    (∀ x, Mono (h x)) →
    (∀ x, h x ≫ (Q x).toBase = (P x).toBase) →
    (∀ x, (P x).marking i ≫ h x = (Q x).marking j) →
    (∀ x (T : Scheme.{0}) (z : x.base.left ⟶ T) [Surjective z] (v : T ⟶ (Q x).total),
      z ≫ v = (P x).marking i ≫ h x → ∃ w : T ⟶ (P x).total, w ≫ h x = v) →
    (∀ x y (u : J.obj x ⟶ J.obj y), ∃ (l : (P x).total ⟶ (P y).total) (k : (Q x).total ⟶ (Q y).total),
      h x ≫ k = l ≫ h y ∧ C ((M a).map u) ≫ (e y).hom = (e x).hom ≫ yoneda.map l ∧
      C ((M b).map u) ≫ (d y).hom = (d x).hom ≫ yoneda.map k) →
    Nonempty (L₂.carrier ≅ L₁.carrier) := by
  intro J cover F G P Q e d h ep dp em dm mono base mark lift arrow
  let V := fun R : CommRingCat.{0} => Σ u : Spec R ⟶ S, X.val.obj ⟨op (Over.mk u)⟩
  let w := fun {R} (i : V R) => (⟨Over.mk i.1, i.2⟩ : X.val.CoGrothendieck)
  let I := fun (R : CommRingCat.{0}) (x : Z.toSchPseudofunctor.obj ⟨op (Spec R)⟩) =>
    {y : V R // (J.obj (w y)).fiber = x}
  let c := fun x => (e x).hom ≫ yoneda.map (h x) ≫ (d x).inv
  let c₀ : ∀ {R : CommRingCat.{0}} (x : Z.toSchPseudofunctor.obj ⟨op (Spec R)⟩) (_ : I R x),
      (familyOf ((a.app ⟨op (Spec R)⟩).toFunctor.obj x)).space.left.obj ⟶
      (familyOf ((b.app ⟨op (Spec R)⟩).toFunctor.obj x)).space.left.obj := by
    rintro R _ ⟨y,rfl⟩
    exact c (w y)
  refine bigJFixed_cap_lifts i j a b h₁ h₂ I (bigJFixed_cap_slice p cover) c₀ ?_ ?_
  · rintro R S _ _ ⟨x₀,rfl⟩ ⟨y₀,rfl⟩ u r s
    let x := w x₀
    let y := w y₀
    obtain ⟨l,k,sq,hl,hk⟩ := arrow x y u
    unfold r s
    erw [← Stack.markedCurveTotalMap_def ((M b).map u), ← Stack.markedCurveTotalMap_def ((M a).map u)]
    change c x ≫ C ((M b).map u) = C ((M a).map u) ≫ c y
    apply (cancel_mono (d y).hom).mp
    dsimp only [c]
    erw [Category.assoc, hk, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      Category.assoc (C ((M a).map u)), Category.assoc (e y).hom, Category.assoc (yoneda.map (h y)), Iso.inv_hom_id, Category.comp_id,
      ← Category.assoc (C ((M a).map u)), hl, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, sq]
    rfl

  · rintro R _ ⟨x₀,rfl⟩ N
    let x := w x₀
    have := mono x
    refine bigJFixed_cap_chart (F x) (G x) i j (c x) ?_ ?_ (h x) (e x) (d x)
      (by simp only [c, Category.assoc, Iso.inv_hom_id, Category.comp_id]) ((P x).marking i)
      (congrArg (fun f => f.app (op x.base.left) (𝟙 _)) (em x)) (lift x) N
    · dsimp only [c]
      erw [← dp x, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← yoneda.map_comp, base x, ep x]
    · apply (cancel_mono (d x).hom).mp
      dsimp only [c]
      erw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        ← Category.assoc, em x, ← yoneda.map_comp, mark x, dm x]

end HodgeAtoms
