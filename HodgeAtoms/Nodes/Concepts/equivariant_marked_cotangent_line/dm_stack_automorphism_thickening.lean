module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_etale_thickening_points
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.yoneda_equiv_inverse_obj
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import Mathlib.AlgebraicGeometry.Sites.Fpqc

public section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces

open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- An object of a stack over a scheme lifts, étale locally on the scheme, to a representable
étale surjective atlas. -/
private theorem exists_etaleCover_atlas_lift {X : StackInGroupoids.{u}} {U : Scheme.{u}}
    (a : StackInGroupoids.Hom (schemeStack U) X)
    (haE : IsRepresentableWith (HoldsViaSome @Etale) a)
    (haS : IsRepresentableWith (HoldsViaSome @Surjective) a) (T : Scheme.{u})
    (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    ∃ (V : Scheme.{u}) (e : V ⟶ T), Etale e ∧ Surjective e ∧ ∃ s : V ⟶ U,
      Nonempty ((a.app (.mk (op V))).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op V)).symm s) ≅
        (X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) := by
  let t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor :=
    (StackInGroupoids.yonedaEquiv T X).inverse.obj x
  obtain ⟨R, hR⟩ := ((isRepresentableWith_iff a).1 haE).2.2 T t
  obtain ⟨R', hR'⟩ := ((isRepresentableWith_iff a).1 haS).2.2 T t
  obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists R.toBase).1 hR
  obtain ⟨π', hπ'⟩ := (holdsViaSome_iff_exists R'.toBase).1 hR'
  obtain ⟨d, hd⟩ := space_representation_iso_over_base R R'
  let e : π.U ⟶ T := yoneda.preimage (π.a ≫ R.toBase)
  let e' : π'.U ⟶ T := yoneda.preimage (π'.a ≫ R'.toBase)
  have ha := π.isEtaleAtlas
  have rep := ha.etale.rep
  let m : yoneda.obj π'.U ⟶ R.space := π'.a ≫ d.inv
  have hsurj : Surjective e := by
    have h₁ : Surjective (rep.snd m) := ha.surjective.property_snd m
    have h₂ : Surjective e' := hπ'
    have hsq : yoneda.preimage (rep.fst m) ≫ e = rep.snd m ≫ e' := by
      apply yoneda.map_injective
      simp only [e, e', Functor.map_comp, Functor.map_preimage]
      rw [← Category.assoc, (rep.isPullback m).w]
      simp only [m, Category.assoc, ← hd, Iso.inv_hom_id_assoc]
    have : Surjective (yoneda.preimage (rep.fst m) ≫ e) := by
      rw [hsq]; infer_instance
    exact Surjective.of_comp (yoneda.preimage (rep.fst m)) e
  refine ⟨π.U, e, hπ, hsurj, ?_⟩
  let y : R.space.obj (op π.U) := yonedaEquiv π.a
  have hy : R.toBase.app (op π.U) y = e := by
    apply yonedaEquiv.symm.injective
    have h₃ : R.toBase.app (op π.U) y = yonedaEquiv (π.a ≫ R.toBase) :=
      (yonedaEquiv_comp π.a R.toBase).symm
    rw [h₃, Equiv.symm_apply_apply]
    exact (yoneda.map_preimage _).symm
  have hsnd : (R.objOf y).snd =
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op π.U)).symm e := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op π.U)).injective
    rw [Equiv.apply_symm_apply, ← SpaceRep.toBase_app]
    exact hy
  refine ⟨Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op π.U) (R.objOf y).fst, ⟨?_⟩⟩
  refine eqToIso (congrArg (a.app (.mk (op π.U))).toFunctor.obj
    (Equiv.symm_apply_apply _ _)) ≪≫ (R.objOf y).iso ≪≫ eqToIso ?_
  refine (congrArg (t.app (.mk (op π.U))).toFunctor.obj hsnd).trans ?_
  exact yonedaEquiv_inverse_obj T π.U X x e

/-- Restricting an endomorphism along a composite is trivial exactly when restricting it twice
is. -/
private theorem map_comp_eq_id_iff (F : SchPseudofunctor.{u}) {A B C : Scheme.{u}} (f : B ⟶ A)
    (g : C ⟶ B) {x : F.obj (.mk (op A))} (φ : x ⟶ x) :
    (F.map (g ≫ f).op.toLoc).toFunctor.map φ = 𝟙 _ ↔
      (F.map g.op.toLoc).toFunctor.map ((F.map f.op.toLoc).toFunctor.map φ) = 𝟙 _ := by
  let N := Cat.Hom.toNatIso (F.mapComp f.op.toLoc g.op.toLoc)
  have hn : (F.map (g ≫ f).op.toLoc).toFunctor.map φ ≫ N.hom.app x =
      N.hom.app x ≫
        (F.map g.op.toLoc).toFunctor.map ((F.map f.op.toLoc).toFunctor.map φ) :=
    N.hom.naturality φ
  constructor
  · intro h
    rw [h] at hn
    exact (cancel_epi (N.hom.app x)).1 (hn.symm.trans ((Category.id_comp _).trans
      (Category.comp_id _).symm))
  · intro h
    rw [h] at hn
    exact (cancel_mono (N.hom.app x)).1 (hn.trans ((Category.comp_id _).trans
      (Category.id_comp _).symm))

/-- A Deligne–Mumford stack has no nontrivial automorphism which becomes trivial after a
surjective morphism of schemes. -/
@[blueprint "dm_stack_automorphism_thickening"]
theorem dmStackAut_eq_id_of_surjective {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {T T0 : Scheme.{u}} (j : T0 ⟶ T) [Surjective j]
    {x : X.toSchPseudofunctor.obj (.mk (op T))} (γ : x ≅ x)
    (hγ : (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map γ.hom = 𝟙 _) : γ.hom = 𝟙 x := by
  obtain ⟨U, a, haE, haS⟩ := hX.exists_etale_atlas
  obtain ⟨V, e, he, hes, s, ⟨θ⟩⟩ := exists_etaleCover_atlas_lift a haE haS T x
  have hloc : (X.toSchPseudofunctor.map e.op.toLoc).toFunctor.map γ.hom = 𝟙 _ := by
    let j' : pullback j e ⟶ V := pullback.snd j e
    have : Surjective j' := by dsimp only [j']; infer_instance
    let η := θ ≪≫ (X.toSchPseudofunctor.map e.op.toLoc).toFunctor.mapIso γ ≪≫ θ.symm
    have h₀ : (X.toSchPseudofunctor.map j'.op.toLoc).toFunctor.map
        ((X.toSchPseudofunctor.map e.op.toLoc).toFunctor.map γ.hom) = 𝟙 _ := by
      refine (map_comp_eq_id_iff X.toSchPseudofunctor e j' γ.hom).1 ?_
      rw [show j' ≫ e = pullback.fst j e ≫ j from pullback.condition.symm]
      refine (map_comp_eq_id_iff X.toSchPseudofunctor j (pullback.fst j e) γ.hom).2 ?_
      rw [hγ, CategoryTheory.Functor.map_id]
    have hη : (X.toSchPseudofunctor.map j'.op.toLoc).toFunctor.map η.hom = 𝟙 _ := by
      simp only [η, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
        CategoryTheory.Functor.map_comp]
      rw [h₀, Category.id_comp, ← CategoryTheory.Functor.map_comp, θ.hom_inv_id,
        CategoryTheory.Functor.map_id]
    have key := etaleStackPoints_eq_of_surjective a haE j' s s rfl η rfl (hη.trans (by
      rw [eqToHom_refl, Category.id_comp]
      exact ((Cat.Hom.toNatIso (a.naturality j'.op.toLoc)).app _).inv_hom_id.symm))
    obtain ⟨h, hk⟩ := key
    have hη1 : η.hom = 𝟙 _ := hk.trans (eqToHom_refl _ _)
    have : θ.hom ≫ (X.toSchPseudofunctor.map e.op.toLoc).toFunctor.map γ.hom =
        θ.hom ≫ 𝟙 _ := by
      rw [Category.comp_id]
      have h₄ := congrArg (fun f => f ≫ θ.hom) hη1
      simpa [η] using h₄
    exact (cancel_epi θ.hom).1 this
  have hcover : Sieve.generate (Presieve.singleton e) ∈ Scheme.fppfTopology T := by
    have hmem : Presieve.singleton e ∈ Scheme.fppfPrecoverage T := by
      refine ⟨?_, ?_⟩
      · rw [Presieve.mem_comap_jointlySurjectivePrecoverage_iff]
        intro y
        obtain ⟨z, hz⟩ := e.surjective y
        exact ⟨_, e, Presieve.singleton_self e, z, hz⟩
      · intro Z g hg
        cases hg
        exact ⟨inferInstance, inferInstance⟩
    exact Precoverage.generate_mem_toGrothendieck hmem
  have := X.isStack
  refine Pseudofunctor.IsPrestack.hom_ext (J := Scheme.fppfTopology) hcover ?_
  rintro Z g ⟨W, k, _, ⟨⟩, rfl⟩
  rw [CategoryTheory.Functor.map_id]
  refine (map_comp_eq_id_iff X.toSchPseudofunctor e k γ.hom).2 ?_
  rw [hloc, CategoryTheory.Functor.map_id]

end HodgeAtoms.Stack
