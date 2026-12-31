module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space

/-!
# An equivalence over a base carries the Deligne–Mumford diagonal condition
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For stacks in groupoids `𝒳`, `𝒴` on schemes and a morphism `e : 𝒳 ⟶ 𝒴` whose component over
every scheme is an equivalence of fibre groupoids: if `𝒳` is an algebraic stack whose every
`Isom_T(a, b) ⟶ h_T` is formally unramified and locally of finite type on some étale
presentation, so is `𝒴`. -/
@[blueprint "def.stack_layer.users.dm_realization.equivalence_invariance.dm_diagonal"]
theorem equivalence_invariance_dm_diagonal {𝒳 𝒴 : StackInGroupoids.{u}}
    (e : StackInGroupoids.Hom 𝒳 𝒴) (he : e.IsFiberwiseEquiv)
    (h : IsAlgebraicStack 𝒳 ∧
      ∀ (T : Scheme.{u}) (a b : StackInGroupoids.Hom (schemeStack T) 𝒳) (R : SpaceRep a b),
        ∃ π : EtalePresentation R.isomSpace,
          FormallyUnramified (yoneda.preimage (π.a ≫ R.isomToBase)) ∧
            LocallyOfFiniteType (yoneda.preimage (π.a ≫ R.isomToBase))) :
    IsAlgebraicStack 𝒴 ∧
      ∀ (T : Scheme.{u}) (a b : StackInGroupoids.Hom (schemeStack T) 𝒴) (R : SpaceRep a b),
        ∃ π : EtalePresentation R.isomSpace,
          FormallyUnramified (yoneda.preimage (π.a ≫ R.isomToBase)) ∧
            LocallyOfFiniteType (yoneda.preimage (π.a ≫ R.isomToBase)) := by
  classical
  open scoped Bicategory Pseudofunctor.StrongTrans in
  have : ∀ c : LocallyDiscrete Scheme.{u}ᵒᵖ, (e.app c).toFunctor.IsEquivalence := fun c =>
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff e).mp he c.as.unop
  let E : Bicategory.Equivalence 𝒳.toSchPseudofunctor 𝒴.toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence e
  have hEinv : ∀ c : Scheme.{u}ᵒᵖ, (E.inv.app ⟨c⟩).toFunctor.IsEquivalence := fun c => by
    have η := Iso.mk (E.counit.inv.as.app ⟨c⟩) (E.counit.hom.as.app ⟨c⟩)
      (congrArg (fun z => z.as.app ⟨c⟩) E.counit.inv_hom_id)
      (congrArg (fun z => z.as.app ⟨c⟩) E.counit.hom_inv_id)
    have ε := Iso.mk (E.unit.inv.as.app ⟨c⟩) (E.unit.hom.as.app ⟨c⟩)
      (congrArg (fun z => z.as.app ⟨c⟩) E.unit.inv_hom_id)
      (congrArg (fun z => z.as.app ⟨c⟩) E.unit.hom_inv_id)
    apply Functor.IsEquivalence.mk' (E.hom.app ⟨c⟩).toFunctor
    · simpa using CategoryTheory.Cat.Hom.toNatIso η
    · simpa using CategoryTheory.Cat.Hom.toNatIso ε
  constructor
  · refine ⟨fun U a => ?_, ?_⟩
    · exact ((representability_for_artin_clauses_transport E.symm U a).1).mpr
        (h.1.diagonal U (a ≫ E.inv))
    · obtain ⟨A⟩ := h.1.nonempty_smoothAtlas
      exact ⟨{
        U := A.U
        map := A.map ≫ E.hom
        isSmooth := ((representability_for_artin_clauses_transport E A.U A.map).2.1).mp A.isSmooth
        isSurjective :=
          ((representability_for_artin_clauses_transport E A.U A.map).2.2).mp A.isSurjective
      }⟩
  · have htransport :
        ∀ (k : 𝒴.toSchPseudofunctor ⟶ 𝒳.toSchPseudofunctor),
          (∀ c : Scheme.{u}ᵒᵖ, (k.app ⟨c⟩).toFunctor.FullyFaithful) →
          ∀ (T : Scheme.{u}) (a b : StackInGroupoids.Hom (schemeStack T) 𝒴) (R : SpaceRep a b),
            ∃ π : EtalePresentation R.isomSpace,
              FormallyUnramified (yoneda.preimage (π.a ≫ R.isomToBase)) ∧
                LocallyOfFiniteType (yoneda.preimage (π.a ≫ R.isomToBase)) := by
      intro k hkFF T a b R
      let F : ∀ c : Scheme.{u}ᵒᵖ,
          CategoricalPullback (a.app ⟨c⟩).toFunctor (b.app ⟨c⟩).toFunctor ⥤
            CategoricalPullback ((a ≫ k).app ⟨c⟩).toFunctor ((b ≫ k).app ⟨c⟩).toFunctor := fun c =>
        { obj := fun x =>
            { fst := x.fst
              snd := x.snd
              iso := (k.app ⟨c⟩).toFunctor.mapIso x.iso }
          map := fun φ =>
            { fst := φ.fst
              snd := φ.snd
              w := by
                change (k.app ⟨c⟩).toFunctor.map ((a.app ⟨c⟩).toFunctor.map φ.fst) ≫
                    (k.app ⟨c⟩).toFunctor.map _ =
                  (k.app ⟨c⟩).toFunctor.map _ ≫
                    (k.app ⟨c⟩).toFunctor.map ((b.app ⟨c⟩).toFunctor.map φ.snd)
                rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, φ.w] }
          map_id := fun x => by
            apply CategoricalPullback.hom_ext <;> rfl
          map_comp := fun φ ψ => by
            apply CategoricalPullback.hom_ext <;> rfl }
      have hFequiv : ∀ c : Scheme.{u}ᵒᵖ, (F c).IsEquivalence := fun c => by
        have hFF : (F c).FullyFaithful :=
          { preimage := fun {x y} ψ =>
              { fst := ψ.fst
                snd := ψ.snd
                w := by
                  apply (hkFF c).map_injective
                  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
                  exact ψ.w }
            map_preimage := fun {x y} ψ => by
              apply CategoricalPullback.hom_ext <;> rfl
            preimage_map := fun {x y} φ => by
              apply CategoricalPullback.hom_ext <;> rfl }
        have := hFF.full
        have := hFF.faithful
        have hES : (F c).EssSurj := by
          constructor
          intro z
          let x : CategoricalPullback (a.app ⟨c⟩).toFunctor (b.app ⟨c⟩).toFunctor :=
            ⟨z.fst, z.snd, (hkFF c).preimageIso z.iso⟩
          refine ⟨x, ⟨CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩⟩
          erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
            Category.id_comp, Category.comp_id]
          exact ((hkFF c).map_preimage z.iso.hom).symm
        exact {}
      have hFnat : ∀ {c c' : Scheme.{u}ᵒᵖ} (u : c ⟶ c'),
          TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u ⋙ F c' ≅ F c ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a ≫ k) (b ≫ k) u := by
        intro c c' u
        refine NatIso.ofComponents
          (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_) ?_
        · have h1 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u).obj x).iso.hom =
              (a.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
                (𝒴.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.hom ≫
                  (b.naturality u.toLoc).inv.toNatTrans.app x.snd :=
            twoFibreProduct_map_obj_iso_hom.{u, u + 1} a b u x
          have h2 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a ≫ k) (b ≫ k) u).obj ((F c).obj x)).iso.hom =
              ((a ≫ k).naturality u.toLoc).hom.toNatTrans.app x.fst ≫
                (𝒳.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  ((k.app ⟨c⟩).toFunctor.map x.iso.hom) ≫
                  ((b ≫ k).naturality u.toLoc).inv.toNatTrans.app x.snd :=
            twoFibreProduct_map_obj_iso_hom.{u, u + 1} (a ≫ k) (b ≫ k) u ((F c).obj x)
          erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
            Category.id_comp, Category.comp_id]
          change ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a ≫ k) (b ≫ k) u).obj ((F c).obj x)).iso.hom =
            (k.app ⟨c'⟩).toFunctor.map ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u).obj x).iso.hom
          rw [h1, h2]
          have ha := Pseudofunctor.StrongTrans.comp_naturality_hom_app a k u.toLoc x.fst
          have hb_hom := Pseudofunctor.StrongTrans.comp_naturality_hom_app b k u.toLoc x.snd
          have hb : ((b ≫ k).naturality u.toLoc).inv.toNatTrans.app x.snd =
              (k.naturality u.toLoc).inv.toNatTrans.app ((b.app ⟨c⟩).toFunctor.obj x.snd) ≫
                (k.app ⟨c'⟩).toFunctor.map ((b.naturality u.toLoc).inv.toNatTrans.app x.snd) := by
            let I1 := (Cat.Hom.toNatIso ((b ≫ k).naturality u.toLoc)).app x.snd
            let I2 := (Cat.Hom.toNatIso (k.naturality u.toLoc)).app ((b.app ⟨c⟩).toFunctor.obj x.snd)
            let I3 := (k.app ⟨c'⟩).toFunctor.mapIso
              ((Cat.Hom.toNatIso (b.naturality u.toLoc)).app x.snd)
            have hhom : I1.hom = I3.hom ≫ I2.hom := hb_hom
            show I1.inv = I2.inv ≫ I3.inv
            exact (Iso.inv_eq_inv I1 (I3 ≪≫ I2)).mpr hhom
          have hk_nat := (k.naturality u.toLoc).hom.toNatTrans.naturality x.iso.hom
          have hk_cancel :
              (k.naturality u.toLoc).hom.toNatTrans.app ((a.app ⟨c⟩).toFunctor.obj x.fst) ≫
                (𝒳.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  ((k.app ⟨c⟩).toFunctor.map x.iso.hom) ≫
                  (k.naturality u.toLoc).inv.toNatTrans.app ((b.app ⟨c⟩).toFunctor.obj x.snd) =
              (k.app ⟨c'⟩).toFunctor.map
                ((𝒴.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.hom) := by
            have hni :
                (k.naturality u.toLoc).hom.toNatTrans.app ((b.app ⟨c⟩).toFunctor.obj x.snd) ≫
                  (k.naturality u.toLoc).inv.toNatTrans.app ((b.app ⟨c⟩).toFunctor.obj x.snd) =
                𝟙 _ :=
              Cat.Hom.hom_inv_id_toNatTrans_app (k.naturality u.toLoc) _
            calc (k.naturality u.toLoc).hom.toNatTrans.app ((a.app ⟨c⟩).toFunctor.obj x.fst) ≫
                  (𝒳.toSchPseudofunctor.map u.toLoc).toFunctor.map
                    ((k.app ⟨c⟩).toFunctor.map x.iso.hom) ≫
                    (k.naturality u.toLoc).inv.toNatTrans.app ((b.app ⟨c⟩).toFunctor.obj x.snd)
                = ((k.naturality u.toLoc).hom.toNatTrans.app ((a.app ⟨c⟩).toFunctor.obj x.fst) ≫
                    (𝒳.toSchPseudofunctor.map u.toLoc).toFunctor.map
                      ((k.app ⟨c⟩).toFunctor.map x.iso.hom)) ≫
                    (k.naturality u.toLoc).inv.toNatTrans.app ((b.app ⟨c⟩).toFunctor.obj x.snd) := by
                  rw [Category.assoc]
              _ = ((k.app ⟨c'⟩).toFunctor.map
                    ((𝒴.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.hom) ≫
                    (k.naturality u.toLoc).hom.toNatTrans.app ((b.app ⟨c⟩).toFunctor.obj x.snd)) ≫
                    (k.naturality u.toLoc).inv.toNatTrans.app ((b.app ⟨c⟩).toFunctor.obj x.snd) := by
                  erw [← hk_nat]
                  rfl
              _ = (k.app ⟨c'⟩).toFunctor.map
                    ((𝒴.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.hom) := by
                  erw [Category.assoc, hni, Category.comp_id]
          rw [ha, hb]
          erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
          calc ((k.app ⟨c'⟩).toFunctor.map ((a.naturality u.toLoc).hom.toNatTrans.app x.fst) ≫
                (k.naturality u.toLoc).hom.toNatTrans.app ((a.app ⟨c⟩).toFunctor.obj x.fst)) ≫
                (𝒳.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  ((k.app ⟨c⟩).toFunctor.map x.iso.hom) ≫
                ((k.naturality u.toLoc).inv.toNatTrans.app ((b.app ⟨c⟩).toFunctor.obj x.snd) ≫
                  (k.app ⟨c'⟩).toFunctor.map ((b.naturality u.toLoc).inv.toNatTrans.app x.snd))
              = (k.app ⟨c'⟩).toFunctor.map ((a.naturality u.toLoc).hom.toNatTrans.app x.fst) ≫
                  ((k.naturality u.toLoc).hom.toNatTrans.app ((a.app ⟨c⟩).toFunctor.obj x.fst) ≫
                    (𝒳.toSchPseudofunctor.map u.toLoc).toFunctor.map
                      ((k.app ⟨c⟩).toFunctor.map x.iso.hom) ≫
                    (k.naturality u.toLoc).inv.toNatTrans.app ((b.app ⟨c⟩).toFunctor.obj x.snd)) ≫
                  (k.app ⟨c'⟩).toFunctor.map ((b.naturality u.toLoc).inv.toNatTrans.app x.snd) := by
                simp only [Category.assoc]
            _ = (k.app ⟨c'⟩).toFunctor.map ((a.naturality u.toLoc).hom.toNatTrans.app x.fst) ≫
                  (k.app ⟨c'⟩).toFunctor.map
                    ((𝒴.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.hom) ≫
                  (k.app ⟨c'⟩).toFunctor.map ((b.naturality u.toLoc).inv.toNatTrans.app x.snd) := by
                rw [hk_cancel]
        · intro x y φ
          apply CategoricalPullback.hom_ext <;>
            exact (Category.comp_id _).trans (Category.id_comp _).symm
      let R' : SpaceRep (a ≫ k) (b ≫ k) :=
        { space := R.space
          isAlgebraicSpace := R.isAlgebraicSpace
          equiv := fun c => R.equiv c ⋙ F c
          isEquivalence := fun c => by
            have := R.isEquivalence c
            have := hFequiv c
            infer_instance
          naturality := fun {c c'} u =>
            (Functor.associator _ _ _).symm ≪≫
              Functor.isoWhiskerRight (R.naturality u) (F c') ≪≫
              Functor.associator _ _ _ ≪≫
              Functor.isoWhiskerLeft (R.equiv c) (hFnat u) ≪≫
              (Functor.associator _ _ _).symm }
      exact h.2 T (a ≫ k) (b ≫ k) R'
    exact htransport E.inv (fun c => by
      have := hEinv c
      exact Functor.FullyFaithful.ofFullyFaithful _)

end HodgeAtoms.Stack
