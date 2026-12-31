module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.fiber_compatibility
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.base_data.sum_fields_trans
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.base_data.sum_fields_sum

public noncomputable section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B) (d' : A' ⟶ B')

/-- Assembly step for the sum-fields node: from the packaged trans, sum and zero
components (with the fibre structures abstracted as `M`, `M'`, `S`, `S'`), build the
monoidal stack-morphism data by the structure constructor and read off its components. -/
private theorem assemble
    {M : ∀ U : C, MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩)}
    {M' : ∀ U : C, MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩)}
    {S : ∀ U : C, letI := M U; SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩)}
    {S' : ∀ U : C, letI := M' U; SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩)}
    (η : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B'), d ≫ φ₁ = φ₀ ≫ d' →
        Pseudofunctor.StrongTrans (abelianQuotientStack J A B d) (abelianQuotientStack J A' B' d'))
    (happ : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C),
        (η φ₀ φ₁ h).app ⟨op U⟩ =
          (QuotientObject.pushforward (J := J.over U) ((J.overPullback AddCommGrpCat U).map φ₀)
            ((J.overPullback AddCommGrpCat U).map φ₁)
            (by rw [← Functor.map_comp, ← Functor.map_comp, h])).toCatHom)
    (hnat : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') {U V : C} (g : V ⟶ U),
        (η φ₀ φ₁ h).naturality g.op.toLoc =
          eqToIso (congrArg (fun F => (abelianQuotientStack J A B d).map g.op.toLoc ≫ F)
            (happ φ₀ φ₁ h V)) ≪≫
          Cat.Hom.isoMk (QuotientObject.restrictionPullbackComparison φ₀ φ₁ h g) ≪≫
          eqToIso (congrArg (fun F => F ≫ (abelianQuotientStack J A' B' d').map g.op.toLoc)
            (happ φ₀ φ₁ h U).symm))
    (b : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          M U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          M' U
        letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          S U
        letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          S' U
        ((η φ₀ φ₁ h).app ⟨op U⟩).toFunctor.Braided)
    (hB : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          M U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          M' U
        letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          S U
        letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          S' U
        let restrict := J.overPullback AddCommGrpCat U
        HEq (b φ₀ φ₁ h U)
          (Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
            (restrict.map φ₀) 0 (restrict.map φ₁) 0
            (restrict.map_commSq (CommSq.mk h)).w (by simp)).1))
    (sr : ∀ {U V : C} (g : V ⟶ U),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          M U
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op V⟩) :=
          M V
        ((abelianQuotientStack J A B d).map g.op.toLoc).toFunctor.Monoidal)
    (tr : ∀ {U V : C} (g : V ⟶ U),
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          M' U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op V⟩) :=
          M' V
        ((abelianQuotientStack J A' B' d').map g.op.toLoc).toFunctor.Monoidal)
    (hrestr : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') {U V : C} (g : V ⟶ U),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          M U
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op V⟩) :=
          M V
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          M' U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op V⟩) :=
          M' V
        letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          S U
        letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op V⟩) :=
          S V
        letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          S' U
        letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op V⟩) :=
          S' V
        letI := b φ₀ φ₁ h U
        letI := b φ₀ φ₁ h V
        letI := sr g
        letI := tr g
        letI : ((abelianQuotientStack J A B d).map g.op.toLoc ≫ (η φ₀ φ₁ h).app ⟨op V⟩).toFunctor.LaxMonoidal :=
          inferInstanceAs (((abelianQuotientStack J A B d).map g.op.toLoc).toFunctor ⋙ ((η φ₀ φ₁ h).app ⟨op V⟩).toFunctor).LaxMonoidal
        letI : ((η φ₀ φ₁ h).app ⟨op U⟩ ≫ (abelianQuotientStack J A' B' d').map g.op.toLoc).toFunctor.LaxMonoidal :=
          inferInstanceAs (((η φ₀ φ₁ h).app ⟨op U⟩).toFunctor ⋙ ((abelianQuotientStack J A' B' d').map g.op.toLoc).toFunctor).LaxMonoidal
        NatTrans.IsMonoidal ((η φ₀ φ₁ h).naturality g.op.toLoc).hom.toNatTrans)
    (σ : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (_h : d ≫ φ₁ = φ₀ ≫ d') (_k : d ≫ ψ₁ = ψ₀ ≫ d'),
        Pseudofunctor.StrongTrans (abelianQuotientStack J A B d) (abelianQuotientStack J A' B' d'))
    (τ : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          M U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          M' U
        ((σ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩).toFunctor.Monoidal)
    (Γ : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d'),
        Pseudofunctor.StrongTrans.Modification
          (η (φ₀ + ψ₀) (φ₁ + ψ₁) (by rw [Preadditive.comp_add, Preadditive.add_comp, h, k]))
          (σ φ₀ ψ₀ φ₁ ψ₁ h k))
    (hσapp : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          M' U
        (σ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩ =
          ((((η φ₀ φ₁ h).app ⟨op U⟩).toFunctor.prod' ((η ψ₀ ψ₁ k).app ⟨op U⟩).toFunctor) ⋙
             tensor ((abelianQuotientStack J A' B' d').obj ⟨op U⟩)).toCatHom)
    (hcanon : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          M U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          M' U
        letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          S U
        letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          S' U
        letI := b φ₀ φ₁ h U
        letI := b ψ₀ ψ₁ k U
        let canonical : ((σ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩).toFunctor.Monoidal := by
          rw [hσapp φ₀ ψ₀ φ₁ ψ₁ h k U]
          exact inferInstanceAs ((((η φ₀ φ₁ h).app ⟨op U⟩).toFunctor.prod'
            ((η ψ₀ ψ₁ k).app ⟨op U⟩).toFunctor ⋙
            tensor ((abelianQuotientStack J A' B' d').obj ⟨op U⟩)).Monoidal)
        τ φ₀ ψ₀ φ₁ ψ₁ h k U = canonical)
    (hmono : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          M U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          M' U
        letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          S U
        letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          S' U
        letI := b (φ₀ + ψ₀) (φ₁ + ψ₁) (by rw [Preadditive.comp_add, Preadditive.add_comp, h, k]) U
        letI := τ φ₀ ψ₀ φ₁ ψ₁ h k U
        NatTrans.IsMonoidal ((Γ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩).toNatTrans)
    (hiso : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
        IsIso ((Γ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩))
    (Z : Pseudofunctor.StrongTrans (abelianQuotientStack J A B d) (abelianQuotientStack J A' B' d'))
    (ζ : ∀ U : C,
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          M U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          M' U
        (Z.app ⟨op U⟩).toFunctor.Monoidal)
    (γ : Pseudofunctor.StrongTrans.Modification (η 0 0 (by simp)) Z)
    (hZapp : ∀ U : C,
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          M' U
        Z.app ⟨op U⟩ = ((Functor.const ((abelianQuotientStack J A B d).obj ⟨op U⟩)).obj
          (𝟙_ ((abelianQuotientStack J A' B' d').obj ⟨op U⟩))).toCatHom)
    (hcomp : (∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d')
        (U : C),
        letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) := (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        let restrict := J.overPullback AddCommGrpCat U
        let e := Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
          (restrict.map φ₀) (restrict.map ψ₀) (restrict.map φ₁) (restrict.map ψ₁)
          (restrict.map_commSq (CommSq.mk h)).w (restrict.map_commSq (CommSq.mk k)).w).2
        ∃ (hl : (η (φ₀ + ψ₀) (φ₁ + ψ₁)
              (by rw [Preadditive.comp_add, Preadditive.add_comp, h, k])).app ⟨op U⟩ =
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map (φ₀ + ψ₀)) (restrict.map (φ₁ + ψ₁)) (restrict.map_commSq (CommSq.mk (f := d) (g := (φ₀ + ψ₀)) (h := (φ₁ + ψ₁)) (i := d') (by rw [Preadditive.comp_add, Preadditive.add_comp, h, k]))).w)).toCatHom)
          (hr : (σ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩ = (((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk h)).w)).prod'
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map ψ₀) (restrict.map ψ₁) (restrict.map_commSq (CommSq.mk k)).w)) ⋙
            tensor (sliceQuotientObjects J A' B' d' U)).toCatHom),
          (Γ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk e).hom ≫ eqToHom hr.symm))
    (hγmono : (∀ U : C,
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          M U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          M' U
        letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          S U
        letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          S' U
        letI := b 0 0 (by simp) U
        letI := ζ U
        NatTrans.IsMonoidal (γ.app ⟨op U⟩).toNatTrans))
    (hγiso : ∀ U : C, IsIso (γ.app ⟨op U⟩)) :
    ∃ F : QuotientObject.MonoidalStackMorphism J A B A' B' d d' M M' S S',
      ((∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C),
        (F.trans φ₀ φ₁ h).app ⟨op U⟩ =
          ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk h)).w)).toCatHom) ∧
      (∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C),
        letI := M U
        letI := M' U
        letI := S U
        letI := S' U
        let restrict := J.overPullback AddCommGrpCat U
        HEq (F.fiber φ₀ φ₁ h U)
          (Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
            (restrict.map φ₀) 0 (restrict.map φ₁) 0
            (restrict.map_commSq (CommSq.mk h)).w (by simp)).1)) ∧
      (∀ {U V : C} (g : V ⟶ U),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) := M U
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op V⟩) := M V
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) := M' U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op V⟩) := M' V
        F.sourceRestriction g = sr g ∧ F.targetRestriction g = tr g)) ∧
      (∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
        (comm' : d ≫ ψ₁ = ψ₀ ≫ d'),
        let σ := F.sumTarget φ₀ ψ₀ φ₁ ψ₁ comm comm'
        let Γ := F.sumComparison φ₀ ψ₀ φ₁ ψ₁ comm comm'
        ∀ U : C,
        letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) := (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        let restrict := J.overPullback AddCommGrpCat U
        let e := Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
          (restrict.map φ₀) (restrict.map ψ₀) (restrict.map φ₁) (restrict.map ψ₁)
          (restrict.map_commSq (CommSq.mk comm)).w (restrict.map_commSq (CommSq.mk comm')).w).2
        ∃ (hl : (F.trans (φ₀ + ψ₀) (φ₁ + ψ₁)
              (by rw [Preadditive.comp_add, Preadditive.add_comp, comm, comm'])).app ⟨op U⟩ =
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map (φ₀ + ψ₀)) (restrict.map (φ₁ + ψ₁)) (restrict.map_commSq (CommSq.mk (f := d) (g := (φ₀ + ψ₀)) (h := (φ₁ + ψ₁)) (i := d') (by rw [Preadditive.comp_add, Preadditive.add_comp, comm, comm']))).w)).toCatHom)
          (hr : σ.app ⟨op U⟩ = (((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).prod'
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map ψ₀) (restrict.map ψ₁) (restrict.map_commSq (CommSq.mk comm')).w)) ⋙
            tensor (sliceQuotientObjects J A' B' d' U)).toCatHom),
          Γ.app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk e).hom ≫ eqToHom hr.symm) := by
  refine ⟨QuotientObject.MonoidalStackMorphism.mk η happ hnat b sr tr hrestr σ hσapp τ
      hcanon Γ hmono hiso Z hZapp ζ γ hγmono hγiso, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact happ
  · exact hB
  · intro U V g
    exact ⟨rfl, rfl⟩
  · exact fun φ₀ ψ₀ φ₁ ψ₁ comm comm' U => hcomp φ₀ ψ₀ φ₁ ψ₁ comm comm' U

/-- The restriction structures and their defining equations, from the packaged
existentials. -/
private theorem sumFieldsRestrict
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {A B A' B' : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B) (d' : A' ⟶ B') :
    ∃ (sr : ∀ {U V : C} (g : V ⟶ U),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op V⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) V
        ((abelianQuotientStack J A B d).map g.op.toLoc).toFunctor.Monoidal),
      ∃ (tr : ∀ {U V : C} (g : V ⟶ U),
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op V⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) V
        ((abelianQuotientStack J A' B' d').map g.op.toLoc).toFunctor.Monoidal),
        (∀ {U V : C} (g : V ⟶ U),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op V⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) V
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op V⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) V
        sr g = Classical.choose ((Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))).2 g)) ∧
        (∀ {U V : C} (g : V ⟶ U),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op V⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) V
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op V⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) V
        tr g = Classical.choose ((Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d')))).2 g)) := by
  obtain ⟨η, happ, hnat, b, hB, sr, tr, hsr, htr, hrestr,
    ⟨σ, τ, Γ, hσapp, hcanon, hmono, hiso, Z, ζ, γ, hZapp, hcomp, hγmono, hγiso⟩⟩ :=
    QuotientObject.MonoidalStackMorphism.exists_sum_fields_packaged (d := d) (d' := d')
  exact ⟨sr, tr, hsr, htr⟩

/-- The assembled data for given restriction structures equal to the jointly selected
Picard restriction structures, from the packaged existentials via the assembly step. -/
private theorem sumFieldsAssembledF
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {A B A' B' : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B) (d' : A' ⟶ B')
    (sr : ∀ {U V : C} (g : V ⟶ U),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op V⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) V
        ((abelianQuotientStack J A B d).map g.op.toLoc).toFunctor.Monoidal) (tr : ∀ {U V : C} (g : V ⟶ U),
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op V⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) V
        ((abelianQuotientStack J A' B' d').map g.op.toLoc).toFunctor.Monoidal)
    (hsr : ∀ {U V : C} (g : V ⟶ U),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op V⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) V
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op V⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) V
        sr g = Classical.choose ((Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))).2 g))
    (htr : ∀ {U V : C} (g : V ⟶ U),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op V⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) V
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op V⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) V
        tr g = Classical.choose ((Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d')))).2 g)) :
    (    ∃ F : QuotientObject.MonoidalStackMorphism J A B A' B' d d'
        (Classical.choose (abelianQuotientStack_picardStructure J A B d))
        (Classical.choose (abelianQuotientStack_picardStructure J A' B' d'))
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))),
      ((∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C),
        (F.trans φ₀ φ₁ h).app ⟨op U⟩ =
          ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk h)).w)).toCatHom) ∧
      (∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C),
        letI := (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI := (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI := (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
        letI := (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
        let restrict := J.overPullback AddCommGrpCat U
        HEq (F.fiber φ₀ φ₁ h U)
          (Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
            (restrict.map φ₀) 0 (restrict.map φ₁) 0
            (restrict.map_commSq (CommSq.mk h)).w (by simp)).1)) ∧
      (∀ {U V : C} (g : V ⟶ U),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) := (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op V⟩) := (Classical.choose (abelianQuotientStack_picardStructure J A B d)) V
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) := (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op V⟩) := (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) V
        F.sourceRestriction g = sr g ∧ F.targetRestriction g = tr g)) ∧
      (∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
        (comm' : d ≫ ψ₁ = ψ₀ ≫ d'),
        let σ := F.sumTarget φ₀ ψ₀ φ₁ ψ₁ comm comm'
        let Γ := F.sumComparison φ₀ ψ₀ φ₁ ψ₁ comm comm'
        ∀ U : C,
        letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) := (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        let restrict := J.overPullback AddCommGrpCat U
        let e := Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
          (restrict.map φ₀) (restrict.map ψ₀) (restrict.map φ₁) (restrict.map ψ₁)
          (restrict.map_commSq (CommSq.mk comm)).w (restrict.map_commSq (CommSq.mk comm')).w).2
        ∃ (hl : (F.trans (φ₀ + ψ₀) (φ₁ + ψ₁)
              (by rw [Preadditive.comp_add, Preadditive.add_comp, comm, comm'])).app ⟨op U⟩ =
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map (φ₀ + ψ₀)) (restrict.map (φ₁ + ψ₁)) (restrict.map_commSq (CommSq.mk (f := d) (g := (φ₀ + ψ₀)) (h := (φ₁ + ψ₁)) (i := d') (by rw [Preadditive.comp_add, Preadditive.add_comp, comm, comm']))).w)).toCatHom)
          (hr : σ.app ⟨op U⟩ = (((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).prod'
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map ψ₀) (restrict.map ψ₁) (restrict.map_commSq (CommSq.mk comm')).w)) ⋙
            tensor (sliceQuotientObjects J A' B' d' U)).toCatHom),
          Γ.app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk e).hom ≫ eqToHom hr.symm)) := by
  refine Exists.elim (QuotientObject.MonoidalStackMorphism.exists_sum_fields_packaged
    (d := d) (d' := d')) ?_
  intro η hTail
  refine Exists.elim hTail ?_
  intro happ hTail
  refine Exists.elim hTail ?_
  intro hnat hTail
  refine Exists.elim hTail ?_
  intro b hTail
  refine Exists.elim hTail ?_
  intro hB hTail
  refine Exists.elim hTail ?_
  intro sr' hTail
  refine Exists.elim hTail ?_
  intro tr' hTail
  refine Exists.elim hTail ?_
  intro hsr' hTail
  refine Exists.elim hTail ?_
  intro htr' hAnd
  refine Exists.elim hAnd.2 ?_
  intro σ hTail
  refine Exists.elim hTail ?_
  intro τ hTail
  refine Exists.elim hTail ?_
  intro Γ hTail
  refine Exists.elim hTail ?_
  intro hσapp hTail
  refine Exists.elim hTail ?_
  intro hcanon hTail
  refine Exists.elim hTail ?_
  intro hmono hTail
  refine Exists.elim hTail ?_
  intro hiso hTail
  refine Exists.elim hTail ?_
  intro Z hTail
  refine Exists.elim hTail ?_
  intro ζ hTail
  refine Exists.elim hTail ?_
  intro γ hTail
  refine Exists.elim hTail ?_
  intro hZapp hTail
  refine Exists.elim (assemble (d := d) (d' := d')
      (M := Classical.choose (abelianQuotientStack_picardStructure J A B d))
      (M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d'))
      (S := Classical.choose (Classical.choose_spec
        (abelianQuotientStack_picardStructure J A B d)))
      (S' := Classical.choose (Classical.choose_spec
        (abelianQuotientStack_picardStructure J A' B' d')))
      η happ hnat b hB sr' tr' hAnd.1 σ τ Γ hσapp hcanon hmono hiso Z ζ γ
      hZapp hTail.1 hTail.2.1 hTail.2.2) ?_
  intro F hTailF
  refine ⟨F, ⟨hTailF.1.1, hTailF.1.2.1, ?_⟩, hTailF.2⟩
  intro U V g
  exact ⟨(hTailF.1.2.2 g).1.trans ((hsr' g).trans (hsr g).symm),
    (hTailF.1.2.2 g).2.trans ((htr' g).trans (htr g).symm)⟩

/-- The fibre-compatible monoidal stack-morphism data with its sum components, from the
packaged existentials via the assembly step. -/
private theorem sumFieldsData :     ∃ F : QuotientObject.MonoidalStackMorphism J A B A' B' d d'
        (Classical.choose (abelianQuotientStack_picardStructure J A B d))
        (Classical.choose (abelianQuotientStack_picardStructure J A' B' d'))
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))),
      QuotientObject.MonoidalStackMorphism.fiberCompatible d d' F ∧
      (∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
        (comm' : d ≫ ψ₁ = ψ₀ ≫ d'),
        let σ := F.sumTarget φ₀ ψ₀ φ₁ ψ₁ comm comm'
        let Γ := F.sumComparison φ₀ ψ₀ φ₁ ψ₁ comm comm'
        ∀ U : C,
        let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
        letI := M' U
        let restrict := J.overPullback AddCommGrpCat U
        let e := Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
          (restrict.map φ₀) (restrict.map ψ₀) (restrict.map φ₁) (restrict.map ψ₁)
          (restrict.map_commSq (CommSq.mk comm)).w (restrict.map_commSq (CommSq.mk comm')).w).2
        ∃ (hl : (F.trans (φ₀ + ψ₀) (φ₁ + ψ₁)
              (by rw [Preadditive.comp_add, Preadditive.add_comp, comm, comm'])).app ⟨op U⟩ =
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map (φ₀ + ψ₀)) (restrict.map (φ₁ + ψ₁)) (restrict.map_commSq (CommSq.mk (f := d) (g := (φ₀ + ψ₀)) (h := (φ₁ + ψ₁)) (i := d') (by rw [Preadditive.comp_add, Preadditive.add_comp, comm, comm']))).w)).toCatHom)
          (hr : σ.app ⟨op U⟩ = (((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).prod'
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map ψ₀) (restrict.map ψ₁) (restrict.map_commSq (CommSq.mk comm')).w)) ⋙
            tensor (sliceQuotientObjects J A' B' d' U)).toCatHom),
          Γ.app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk e).hom ≫ eqToHom hr.symm) := by
  obtain ⟨sr, tr, hsr, htr⟩ := sumFieldsRestrict d d'
  obtain ⟨F, ⟨hc1, hc2, hc3⟩, hsum⟩ := sumFieldsAssembledF d d' sr tr hsr htr
  refine ⟨F, ⟨hc1, hc2, ?_⟩, hsum⟩
  intro U V g
  exact ⟨(hc3 g).1.trans (hsr g), (hc3 g).2.trans (htr g)⟩

/-- Under the same slice-site sheafification hypotheses, coefficient universe, and selected
fibrewise Picard structures, contracted products, and local additivity isomorphisms as in the
parent joint-monoidal assignment node, the chain-map pushforwards admit fibre-compatible
monoidal stack-morphism data whose sum modification has the selected local additivity components. -/
@[blueprint "def.stack_layer.users.normal_cone.joint_monoidal_assignment.base_data.sum_fields"]
theorem QuotientObject.MonoidalStackMorphism.exists_fiberCompatible_sum_fields
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {A B A' B' : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B) (d' : A' ⟶ B') :
    ∃ F : QuotientObject.MonoidalStackMorphism J A B A' B' d d'
        (Classical.choose (abelianQuotientStack_picardStructure J A B d))
        (Classical.choose (abelianQuotientStack_picardStructure J A' B' d'))
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))),
      QuotientObject.MonoidalStackMorphism.fiberCompatible d d' F ∧
      (∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
        (comm' : d ≫ ψ₁ = ψ₀ ≫ d'),
        let σ := F.sumTarget φ₀ ψ₀ φ₁ ψ₁ comm comm'
        let Γ := F.sumComparison φ₀ ψ₀ φ₁ ψ₁ comm comm'
        ∀ U : C,
        let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
        letI := M' U
        let restrict := J.overPullback AddCommGrpCat U
        let e := Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
          (restrict.map φ₀) (restrict.map ψ₀) (restrict.map φ₁) (restrict.map ψ₁)
          (restrict.map_commSq (CommSq.mk comm)).w (restrict.map_commSq (CommSq.mk comm')).w).2
        ∃ (hl : (F.trans (φ₀ + ψ₀) (φ₁ + ψ₁)
              (by rw [Preadditive.comp_add, Preadditive.add_comp, comm, comm'])).app ⟨op U⟩ =
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map (φ₀ + ψ₀)) (restrict.map (φ₁ + ψ₁)) (restrict.map_commSq (CommSq.mk (f := d) (g := (φ₀ + ψ₀)) (h := (φ₁ + ψ₁)) (i := d') (by rw [Preadditive.comp_add, Preadditive.add_comp, comm, comm']))).w)).toCatHom)
          (hr : σ.app ⟨op U⟩ = (((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).prod'
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map ψ₀) (restrict.map ψ₁) (restrict.map_commSq (CommSq.mk comm')).w)) ⋙
            tensor (sliceQuotientObjects J A' B' d' U)).toCatHom),
          Γ.app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk e).hom ≫ eqToHom hr.symm) := by
  exact sumFieldsData d d'

end HodgeAtoms.Stack
