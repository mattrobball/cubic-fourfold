module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
public import HodgeAtoms.Nodes.«def».chow.stack_points_topology
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- If `V.objects.prop = ⊤`, irreducibility of the point space `StackPoints Z` with its
`StackPoints.instTopologicalSpace` topology implies irreducibility of the corresponding point
space of `V.toStack`. The proof transports irreducibility along the homeomorphism induced by the
inclusion and the inverse that adds the trivial membership. -/
theorem closedSubstackTop_pointsIrreducible {Z : StackInGroupoids.{u}} {V : ClosedSubstack Z}
    (hV : V.objects.prop = ⊤)
    (hZ : @IrreducibleSpace (StackPoints Z) (StackPoints.instTopologicalSpace Z)) :
    @IrreducibleSpace (StackPoints V.toStack) (StackPoints.instTopologicalSpace V.toStack) := by
  let _ : TopologicalSpace (StackPoints V.toStack) := StackPoints.instTopologicalSpace V.toStack
  let _ : TopologicalSpace (StackPoints Z) := StackPoints.instTopologicalSpace Z
  let ε : Z.toSchPseudofunctor.StrongTrans V.toStack.toSchPseudofunctor :=
    V.lift (Pseudofunctor.StrongTrans.id Z.toSchPseudofunctor)
      (fun T w => by rw [hV]; trivial)
  let fι : StackPoints V.toStack → StackPoints Z := V.pointsMap
  have hcontι : Continuous fι := by
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points V.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V.toStack
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Z) :=
      dmFiniteTypeProperStacks.pointsTopology Z
    exact V.pointsMap_embedding.continuous
  obtain ⟨fε, hcontε, hmkε⟩ := stackPoints_map_continuous ε
  have hinv1 : ∀ x, fε (fι x) = x := by
    intro x
    refine Quot.inductionOn x ?_
    rintro ⟨S, hS, ⟨z, h⟩⟩
    change fε (Quot.mk _ ⟨S, hS, z⟩) = Quot.mk _ ⟨S, hS, ⟨z, h⟩⟩
    rw [hmkε ⟨S, hS, z⟩]
    rfl
  have hinv2 : ∀ x, fι (fε x) = x := by
    intro x
    refine Quot.inductionOn x ?_
    rintro ⟨S, hS, z⟩
    rw [hmkε ⟨S, hS, z⟩]
    rfl
  let hh : StackPoints V.toStack ≃ₜ StackPoints Z :=
    Homeomorph.mk ⟨fι, fε, hinv1, hinv2⟩ hcontι hcontε
  have hirr : IsIrreducible (Set.univ : Set (StackPoints V.toStack)) := by
    simpa [Set.image_univ, hh.symm.range_eq_univ] using
      (IrreducibleSpace.isIrreducible_univ (StackPoints Z)).image hh.symm
        hh.symm.continuous.continuousOn
  exact { toPreirreducibleSpace := ⟨hirr.isPreirreducible⟩, toNonempty := ⟨hirr.nonempty.some⟩ }

/-- Representability of a map into `Z` vs of its corresponding map into the closed substack
`V`: they are equivalent whenever the ambient map factors through the inclusion. -/
theorem closedSubstackTop_repIff {Z : StackInGroupoids.{u}} {V : ClosedSubstack Z} {U : Scheme.{u}}
    {f : (schemeStack U).toSchPseudofunctor.StrongTrans Z.toSchPseudofunctor}
    {f' : (schemeStack U).toSchPseudofunctor.StrongTrans V.toStack.toSchPseudofunctor}
    (hI : (V.objects : Z.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj)
    (hV : V.objects.prop = ⊤)
    (hff : f = Pseudofunctor.StrongTrans.vcomp f'
      (Pseudofunctor.ObjectProperty.ι (V.objects : Z.toSchPseudofunctor.ObjectProperty)))
    (Q : BaseHomProperty.{u}) :
    IsRepresentableWith Q f ↔ IsRepresentableWith Q f' := by
  let P : Z.toSchPseudofunctor.ObjectProperty := V.objects
  have hP : P.IsClosedUnderMapObj := hI
  subst hff
  constructor
  · intro h
    refine ⟨h.1, V.toStack.isGroupoid, ?_⟩
    intro T t'
    let f'₀ : (schemeStack U).toSchPseudofunctor.StrongTrans P.fullsubcategory := f'
    let t'₀ : (schemeStack T).toSchPseudofunctor.StrongTrans P.fullsubcategory := t'
    let t : (schemeStack T).toSchPseudofunctor.StrongTrans Z.toSchPseudofunctor :=
      Pseudofunctor.StrongTrans.vcomp t'₀ P.ι
    obtain ⟨R, hR⟩ := h.2.2 T t
    let Φ : ∀ b : Scheme.{u}ᵒᵖ,
        Limits.CategoricalPullback
            ((Pseudofunctor.StrongTrans.vcomp f' P.ι).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
        Limits.CategoricalPullback (f'₀.app ⟨b⟩).toFunctor (t'₀.app ⟨b⟩).toFunctor := fun b =>
      { obj := fun z =>
          { fst := z.fst
            snd := z.snd
            iso := (P.prop ⟨b⟩).fullyFaithfulι.preimageIso z.iso }
        map := fun g =>
          { fst := g.fst
            snd := g.snd
            w := by
              apply (P.prop ⟨b⟩).fullyFaithfulι.map_injective
              erw [Functor.map_comp, Functor.map_comp]
              exact g.w }
        map_id := fun _ => by ext <;> rfl
        map_comp := fun _ _ => by ext <;> rfl }
    let Ψ : ∀ b : Scheme.{u}ᵒᵖ,
        Limits.CategoricalPullback (f'₀.app ⟨b⟩).toFunctor (t'₀.app ⟨b⟩).toFunctor ⥤
        Limits.CategoricalPullback
            ((Pseudofunctor.StrongTrans.vcomp f' P.ι).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      fun b =>
      { obj := fun z =>
          { fst := z.fst
            snd := z.snd
            iso := (P.prop ⟨b⟩).ι.mapIso z.iso }
        map := fun g =>
          { fst := g.fst
            snd := g.snd
            w := by
              have hw := congrArg (P.prop ⟨b⟩).ι.map g.w
              erw [Functor.map_comp, Functor.map_comp] at hw
              exact hw }
        map_id := fun _ => by ext <;> rfl
        map_comp := fun _ _ => by ext <;> rfl }
    have hΦ_eq : ∀ b : Scheme.{u}ᵒᵖ, (Φ b).IsEquivalence := by
      intro b
      let e : Limits.CategoricalPullback
            ((Pseudofunctor.StrongTrans.vcomp f' P.ι).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ≌
          Limits.CategoricalPullback (f'₀.app ⟨b⟩).toFunctor (t'₀.app ⟨b⟩).toFunctor :=
        { functor := Φ b
          inverse := Ψ b
          unitIso := NatIso.ofComponents (fun z =>
            Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
              erw [Iso.refl_hom, Iso.refl_hom, CategoryTheory.Functor.map_id,
                CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
              rfl))
            (fun g => by ext <;> simp [Φ, Ψ])
          counitIso := NatIso.ofComponents (fun z =>
            Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
              erw [Iso.refl_hom, Iso.refl_hom, CategoryTheory.Functor.map_id,
                CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
              apply (P.prop ⟨b⟩).fullyFaithfulι.map_injective
              rfl))
            (fun g => by ext <;> simp [Φ, Ψ])
          functor_unitIso_comp := fun z => by ext <;> simp [Φ, Ψ] }
      exact e.isEquivalence_functor
    have hΦ_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (Pseudofunctor.StrongTrans.vcomp f' P.ι) t u ⋙ Φ b' ≅
          Φ b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f'₀ t'₀ u := by
      intro b b' u
      refine NatIso.ofComponents (fun z =>
        Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_) ?_
      · erw [Iso.refl_hom, Iso.refl_hom, CategoryTheory.Functor.map_id,
          CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
        apply (P.prop ⟨b'⟩).fullyFaithfulι.map_injective
        change (P.prop ⟨b'⟩).ι.map ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f'₀ t'₀ u).obj ((Φ b).obj z)).iso.hom =
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (Pseudofunctor.StrongTrans.vcomp f' P.ι) t u).obj z).iso.hom
        have hLHS : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f'₀ t'₀ u).obj ((Φ b).obj z)).iso.hom =
            (f'₀.naturality u.toLoc).hom.toNatTrans.app z.fst ≫
              (P.fullsubcategory.map u.toLoc).toFunctor.map ((Φ b).obj z).iso.hom ≫
              (t'₀.naturality u.toLoc).inv.toNatTrans.app z.snd := by
          rfl
        have hRHS : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (Pseudofunctor.StrongTrans.vcomp f' P.ι) t u).obj z).iso.hom =
            ((Pseudofunctor.StrongTrans.vcomp f' P.ι).naturality u.toLoc).hom.toNatTrans.app z.fst ≫
              (Z.toSchPseudofunctor.map u.toLoc).toFunctor.map z.iso.hom ≫
              (t.naturality u.toLoc).inv.toNatTrans.app z.snd := by
          rfl
        rw [hLHS, hRHS]
        erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
        have hp_nat : (P.prop ⟨b'⟩).ι.map ((f'₀.naturality u.toLoc).hom.toNatTrans.app z.fst) =
            ((Pseudofunctor.StrongTrans.vcomp f' P.ι).naturality u.toLoc).hom.toNatTrans.app z.fst :=
          ((Pseudofunctor.StrongTrans.comp_naturality_hom_app f' P.ι u.toLoc z.fst).trans
            (Category.comp_id _)).symm
        have hmap_iso : (P.prop ⟨b'⟩).ι.map
            ((P.fullsubcategory.map u.toLoc).toFunctor.map ((Φ b).obj z).iso.hom) =
            (Z.toSchPseudofunctor.map u.toLoc).toFunctor.map z.iso.hom := rfl
        have ht_hom : (t.naturality u.toLoc).hom.toNatTrans.app z.snd =
            (P.prop ⟨b'⟩).ι.map ((t'₀.naturality u.toLoc).hom.toNatTrans.app z.snd) :=
          (Pseudofunctor.StrongTrans.comp_naturality_hom_app t'₀ P.ι u.toLoc z.snd).trans
            (Category.comp_id _)
        have ht_nat : (P.prop ⟨b'⟩).ι.map ((t'₀.naturality u.toLoc).inv.toNatTrans.app z.snd) =
            (t.naturality u.toLoc).inv.toNatTrans.app z.snd := by
          have h1 : (t'₀.naturality u.toLoc).hom.toNatTrans.app z.snd ≫
              (t'₀.naturality u.toLoc).inv.toNatTrans.app z.snd = 𝟙 _ := by simp
          have h2 : (t.naturality u.toLoc).inv.toNatTrans.app z.snd ≫
              (t.naturality u.toLoc).hom.toNatTrans.app z.snd = 𝟙 _ := by simp
          have hinv : (t.naturality u.toLoc).hom.toNatTrans.app z.snd ≫
              (P.prop ⟨b'⟩).ι.map ((t'₀.naturality u.toLoc).inv.toNatTrans.app z.snd) = 𝟙 _ := by
            rw [ht_hom]
            exact (CategoryTheory.Functor.map_comp (P.prop ⟨b'⟩).ι
              ((t'₀.naturality u.toLoc).hom.toNatTrans.app z.snd)
              ((t'₀.naturality u.toLoc).inv.toNatTrans.app z.snd)).symm.trans
              (by erw [h1]; exact CategoryTheory.Functor.map_id (P.prop ⟨b'⟩).ι _)
          rw [← Category.id_comp ((P.prop ⟨b'⟩).ι.map
            ((t'₀.naturality u.toLoc).inv.toNatTrans.app z.snd))]
          erw [← h2, Category.assoc, hinv, Category.comp_id]
        erw [hp_nat, hmap_iso, ht_nat]
        rfl
      · intro z₁ z₂ g
        ext
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · exact Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _
    let R' : SpaceRep f' t' :=
      { space := R.space
        isAlgebraicSpace := R.isAlgebraicSpace
        equiv := fun b => R.equiv b ⋙ Φ b
        isEquivalence := fun b =>
          haveI := R.isEquivalence b
          haveI := hΦ_eq b
          inferInstanceAs ((R.equiv b ⋙ Φ b).IsEquivalence)
        naturality := fun {b b'} u =>
          (CategoryTheory.Functor.associator _ _ _).symm ≪≫
            CategoryTheory.Functor.isoWhiskerRight (R.naturality u) (Φ b') ≪≫
            CategoryTheory.Functor.associator _ _ _ ≪≫
            CategoryTheory.Functor.isoWhiskerLeft (R.equiv b) (hΦ_nat u) ≪≫
            (CategoryTheory.Functor.associator _ _ _).symm }
    refine ⟨R', ?_⟩
    have hbase : R'.toBase = R.toBase := by
      ext b x
      rfl
    rw [hbase]
    exact hR
  · intro h'
    refine ⟨h'.1, Z.isGroupoid, ?_⟩
    intro T t
    let f'₀ : (schemeStack U).toSchPseudofunctor.StrongTrans P.fullsubcategory := f'
    have hmem : ∀ (T' : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (w : (schemeStack T).toSchPseudofunctor.obj T'), V.objects.prop T' ((t.app T').toFunctor.obj w) := by
      intro T' w
      rw [hV]
      trivial
    let t' : (schemeStack T).toSchPseudofunctor.StrongTrans V.toStack.toSchPseudofunctor :=
      V.lift t hmem
    let t'₀ : (schemeStack T).toSchPseudofunctor.StrongTrans P.fullsubcategory := t'
    obtain ⟨R', hR'⟩ := h'.2.2 T t'
    let Ψ : ∀ b : Scheme.{u}ᵒᵖ,
        Limits.CategoricalPullback (f'₀.app ⟨b⟩).toFunctor (t'₀.app ⟨b⟩).toFunctor ⥤
        Limits.CategoricalPullback
            ((Pseudofunctor.StrongTrans.vcomp f' P.ι).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      fun b =>
      { obj := fun z =>
          { fst := z.fst
            snd := z.snd
            iso := (P.prop ⟨b⟩).ι.mapIso z.iso }
        map := fun g =>
          { fst := g.fst
            snd := g.snd
            w := by
              have hw := congrArg (P.prop ⟨b⟩).ι.map g.w
              erw [Functor.map_comp, Functor.map_comp] at hw
              exact hw }
        map_id := fun _ => by ext <;> rfl
        map_comp := fun _ _ => by ext <;> rfl }
    let Φ : ∀ b : Scheme.{u}ᵒᵖ,
        Limits.CategoricalPullback
            ((Pseudofunctor.StrongTrans.vcomp f' P.ι).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
        Limits.CategoricalPullback (f'₀.app ⟨b⟩).toFunctor (t'₀.app ⟨b⟩).toFunctor := fun b =>
      { obj := fun z =>
          { fst := z.fst
            snd := z.snd
            iso := (P.prop ⟨b⟩).fullyFaithfulι.preimageIso z.iso }
        map := fun g =>
          { fst := g.fst
            snd := g.snd
            w := by
              apply (P.prop ⟨b⟩).fullyFaithfulι.map_injective
              erw [Functor.map_comp, Functor.map_comp]
              exact g.w }
        map_id := fun _ => by ext <;> rfl
        map_comp := fun _ _ => by ext <;> rfl }
    let pbEquiv : ∀ b : Scheme.{u}ᵒᵖ,
        Limits.CategoricalPullback
            ((Pseudofunctor.StrongTrans.vcomp f' P.ι).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ≌
        Limits.CategoricalPullback (f'₀.app ⟨b⟩).toFunctor (t'₀.app ⟨b⟩).toFunctor := fun b =>
      { functor := Φ b
        inverse := Ψ b
        unitIso := NatIso.ofComponents (fun z =>
          Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
            erw [Iso.refl_hom, Iso.refl_hom, CategoryTheory.Functor.map_id,
              CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
            rfl))
          (fun g => by ext <;> simp [Φ, Ψ])
        counitIso := NatIso.ofComponents (fun z =>
          Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
            erw [Iso.refl_hom, Iso.refl_hom, CategoryTheory.Functor.map_id,
              CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
            apply (P.prop ⟨b⟩).fullyFaithfulι.map_injective
            rfl))
          (fun g => by ext <;> simp [Φ, Ψ])
        functor_unitIso_comp := fun z => by ext <;> simp [Φ, Ψ] }
    have hΦ_eq : ∀ b : Scheme.{u}ᵒᵖ, (Ψ b).IsEquivalence := fun b =>
      ((pbEquiv b).symm.isEquivalence_functor)
    have hBackwardNat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f'₀ t'₀ u ⋙ Ψ b' ≅
          Ψ b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (Pseudofunctor.StrongTrans.vcomp f' P.ι) t u := by
      intro b b' u
      refine NatIso.ofComponents (fun z =>
        Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_) ?_
      · erw [Iso.refl_hom, Iso.refl_hom, CategoryTheory.Functor.map_id,
          CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
        change ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (Pseudofunctor.StrongTrans.vcomp f' P.ι) t u).obj ((Ψ b).obj z)).iso.hom =
          ((Ψ b').obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f'₀ t'₀ u).obj z)).iso.hom
        have hLHS : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f'₀ t'₀ u).obj z).iso.hom =
            (f'₀.naturality u.toLoc).hom.toNatTrans.app z.fst ≫
              (P.fullsubcategory.map u.toLoc).toFunctor.map z.iso.hom ≫
              (t'₀.naturality u.toLoc).inv.toNatTrans.app z.snd := by
          rfl
        have hRHS : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (Pseudofunctor.StrongTrans.vcomp f' P.ι) t u).obj ((Ψ b).obj z)).iso.hom =
            ((Pseudofunctor.StrongTrans.vcomp f' P.ι).naturality u.toLoc).hom.toNatTrans.app z.fst ≫
              (Z.toSchPseudofunctor.map u.toLoc).toFunctor.map ((Ψ b).obj z).iso.hom ≫
              (t.naturality u.toLoc).inv.toNatTrans.app z.snd := by
          rfl
        rw [hRHS]
        change ((Pseudofunctor.StrongTrans.vcomp f' P.ι).naturality u.toLoc).hom.toNatTrans.app z.fst ≫
            (Z.toSchPseudofunctor.map u.toLoc).toFunctor.map ((Ψ b).obj z).iso.hom ≫
            (t.naturality u.toLoc).inv.toNatTrans.app z.snd =
          ((P.prop ⟨b'⟩).ι.map ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f'₀ t'₀ u).obj z).iso.hom)
        rw [hLHS]
        erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
        have hp_nat : (P.prop ⟨b'⟩).ι.map ((f'₀.naturality u.toLoc).hom.toNatTrans.app z.fst) =
            ((Pseudofunctor.StrongTrans.vcomp f' P.ι).naturality u.toLoc).hom.toNatTrans.app z.fst :=
          ((Pseudofunctor.StrongTrans.comp_naturality_hom_app f' P.ι u.toLoc z.fst).trans
            (Category.comp_id _)).symm
        have hmap_iso : (P.prop ⟨b'⟩).ι.map
            ((P.fullsubcategory.map u.toLoc).toFunctor.map z.iso.hom) =
            (Z.toSchPseudofunctor.map u.toLoc).toFunctor.map ((P.prop ⟨b⟩).ι.map z.iso.hom) := rfl
        have ht_hom : (t.naturality u.toLoc).hom.toNatTrans.app z.snd =
            (P.prop ⟨b'⟩).ι.map ((t'₀.naturality u.toLoc).hom.toNatTrans.app z.snd) := rfl
        have ht_nat : (P.prop ⟨b'⟩).ι.map ((t'₀.naturality u.toLoc).inv.toNatTrans.app z.snd) =
            (t.naturality u.toLoc).inv.toNatTrans.app z.snd := by
          have h1 : (t'₀.naturality u.toLoc).hom.toNatTrans.app z.snd ≫
              (t'₀.naturality u.toLoc).inv.toNatTrans.app z.snd = 𝟙 _ := by simp
          have h2 : (t.naturality u.toLoc).inv.toNatTrans.app z.snd ≫
              (t.naturality u.toLoc).hom.toNatTrans.app z.snd = 𝟙 _ := by simp
          have hinv : (t.naturality u.toLoc).hom.toNatTrans.app z.snd ≫
              (P.prop ⟨b'⟩).ι.map ((t'₀.naturality u.toLoc).inv.toNatTrans.app z.snd) = 𝟙 _ := by
            rw [ht_hom]
            exact (CategoryTheory.Functor.map_comp (P.prop ⟨b'⟩).ι
              ((t'₀.naturality u.toLoc).hom.toNatTrans.app z.snd)
              ((t'₀.naturality u.toLoc).inv.toNatTrans.app z.snd)).symm.trans
              (by erw [h1]; exact CategoryTheory.Functor.map_id (P.prop ⟨b'⟩).ι _)
          rw [← Category.id_comp ((P.prop ⟨b'⟩).ι.map
            ((t'₀.naturality u.toLoc).inv.toNatTrans.app z.snd))]
          erw [← h2, Category.assoc, hinv, Category.comp_id]
        erw [hp_nat, hmap_iso, ht_nat]
        rfl
      · intro z₁ z₂ g
        ext
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · exact Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _
    let R : SpaceRep (Pseudofunctor.StrongTrans.vcomp f' P.ι) t :=
      { space := R'.space
        isAlgebraicSpace := R'.isAlgebraicSpace
        equiv := fun b => R'.equiv b ⋙ Ψ b
        isEquivalence := fun b => by
          have := R'.isEquivalence b
          exact ((R'.equiv b).asEquivalence.trans (pbEquiv b).symm).isEquivalence_functor
        naturality := fun {b b'} u =>
          (CategoryTheory.Functor.associator _ _ _).symm ≪≫
            CategoryTheory.Functor.isoWhiskerRight (R'.naturality u) (Ψ b') ≪≫
            CategoryTheory.Functor.associator _ _ _ ≪≫
            CategoryTheory.Functor.isoWhiskerLeft (R'.equiv b) (hBackwardNat u) ≪≫
            (CategoryTheory.Functor.associator _ _ _).symm }
    refine ⟨R, ?_⟩
    have hbase : R.toBase = R'.toBase := by
      ext b x
      rfl
    rw [hbase]
    exact hR'


end HodgeAtoms.Stack.IntegralSubstack

