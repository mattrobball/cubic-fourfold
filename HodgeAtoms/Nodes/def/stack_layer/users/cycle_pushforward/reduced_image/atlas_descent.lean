module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Let `G` and `Y` be stacks in groupoids, `p : h_U ⟶ G` a morphism from a scheme that is
representable by algebraic spaces, étale and surjective, `f : G ⟶ Y` a morphism of stacks and `V`
a closed substack of `Y`. If `f ∘ p` sends every object of `h_U`, over every scheme, into `V`, then
`f` sends every object of `G`, over every scheme, into `V`. -/
@[blueprint "reduced_image.atlas_descent"]
theorem ClosedSubstack.map_mem_of_etaleAtlas {G : StackInGroupoids.{u}} {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) G)
    (hpE : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpS : IsRepresentableWith (HoldsViaSome @Surjective) p)
    {Y : StackInGroupoids.{u}} (f : StackInGroupoids.Hom G Y) (V : ClosedSubstack Y)
    (h : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (t : (schemeStack U).toSchPseudofunctor.obj T),
      V.objects.prop T ((f.app T).toFunctor.obj ((p.app T).toFunctor.obj t)))
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : G.toSchPseudofunctor.obj T) :
    V.objects.prop T ((f.app T).toFunctor.obj w) := by
  rcases T with ⟨⟨T₀⟩⟩
  -- Build the 2-Yoneda morphism `h_{T₀} ⟶ G` corresponding to `w`.
  let t : (schemeStack T₀).toSchPseudofunctor.StrongTrans G.toSchPseudofunctor :=
    pointTrans G.toSchPseudofunctor T₀ w
  obtain ⟨R₁, π₁, hπ₁⟩ := hpE.2.2 T₀ t
  obtain ⟨R₂, π₂, hπ₂⟩ := hpS.2.2 T₀ t
  obtain ⟨e, he⟩ := space_representation_iso_over_base R₁ R₂
  let g₁ : π₁.U ⟶ T₀ := yoneda.preimage (π₁.a ≫ R₁.toBase)
  let g₂ : π₂.U ⟶ T₀ := yoneda.preimage (π₂.a ≫ R₂.toBase)
  have hg₁_map : yoneda.map g₁ = π₁.a ≫ R₁.toBase := yoneda.map_preimage _
  have hg₂_map : yoneda.map g₂ = π₂.a ≫ R₂.toBase := yoneda.map_preimage _
  have : Etale g₁ := hπ₁
  have : Surjective g₂ := hπ₂
  -- `g₁` is surjective because `π₁.a` is an étale atlas and `g₂` is surjective over the same base.
  have : Surjective g₁ := by
    let τ : yoneda.obj π₂.U ⟶ R₁.space := π₂.a ≫ e.inv
    let hr := π₁.isEtaleAtlas.relativelyRepresentable
    let q₁ : hr.pullback τ ⟶ π₁.U := hr.fst' τ
    let q₂ : hr.pullback τ ⟶ π₂.U := hr.snd τ
    have : Surjective q₂ := π₁.isEtaleAtlas.surjective_snd τ
    have hcomp : q₁ ≫ g₁ = q₂ ≫ g₂ := by
      apply yoneda.map_injective
      rw [Functor.map_comp, Functor.map_comp, hg₁_map, hg₂_map,
        ← Category.assoc, (hr.isPullback' τ).w]
      have he_inv : e.inv ≫ R₁.toBase = R₂.toBase := by
        rw [← he, Iso.inv_hom_id_assoc]
      simp only [q₂, τ, Category.assoc, he_inv]
    have hq₂g₂ : Surjective (q₂ ≫ g₂) := inferInstance
    rw [← hcomp] at hq₂g₂
    refine ⟨Function.Surjective.of_comp (f := g₁.base) (g := q₁.base) ?_⟩
    simpa [Scheme.Hom.comp_base] using hq₂g₂.surj
  -- Thus `{g₁}` generates an fppf covering sieve of `T₀`.
  have hS : Sieve.generate (Presieve.singleton g₁) ∈ Scheme.fppfTopology T₀ :=
    Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage g₁)
  -- `V` is fppf-local because `V.fullsubcategory` is an fppf stack.
  let P : Y.toSchPseudofunctor.ObjectProperty := V.objects
  let hIso : P.IsClosedUnderIsomorphisms := V.isClosedUnderIsomorphisms
  let hRes : P.IsClosedUnderMapObj := V.isClosedUnderMapObj
  have hStack : P.fullsubcategory.IsStack Scheme.fppfTopology :=
    V.isStack
  let _ := Y.isStack
  have hloc := (HodgeAtoms.SmoothArtin.fullsubcategory_isStack_iff Scheme.fppfTopology
    (fun S => Y.isGroupoid S.unop) P).mp hStack
  -- Pullback of `f(w)` along `g₁` is isomorphic to `f(p(z.fst))`, hence lies in `V`.
  have h_at_U : P.prop ⟨op π₁.U⟩
      ((Y.toSchPseudofunctor.map g₁.op.toLoc).toFunctor.obj
        ((f.app ⟨op T₀⟩).toFunctor.obj w)) := by
    let y : R₁.space.obj (op π₁.U) := (π₁.a.app (op π₁.U)) (𝟙 π₁.U)
    let z := (R₁.equiv (op π₁.U)).obj (show ULift.{u + 1} (Discrete (R₁.space.obj (op π₁.U))) from ⟨⟨y⟩⟩)
    have hpt : pt (yoneda.obj T₀) z.snd = g₁ := by
      have h1 : pt (yoneda.obj T₀) z.snd = (R₁.toBase.app (op π₁.U)) y := rfl
      have h2 : (R₁.toBase.app (op π₁.U)) y = ((π₁.a ≫ R₁.toBase).app (op π₁.U)) (𝟙 π₁.U) := rfl
      rw [h1, h2, ← hg₁_map]
      exact Category.id_comp g₁
    have e₁ : (p.app ⟨op π₁.U⟩).toFunctor.obj z.fst ≅
        (G.toSchPseudofunctor.map g₁.op.toLoc).toFunctor.obj w :=
      z.iso ≪≫ eqToIso (congrArg
        (fun k : (π₁.U ⟶ T₀) => (G.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj w) hpt)
    have e₂ : (f.app ⟨op π₁.U⟩).toFunctor.obj ((p.app ⟨op π₁.U⟩).toFunctor.obj z.fst) ≅
        (Y.toSchPseudofunctor.map g₁.op.toLoc).toFunctor.obj ((f.app ⟨op T₀⟩).toFunctor.obj w) :=
      (f.app ⟨op π₁.U⟩).toFunctor.mapIso e₁ ≪≫
        (Cat.Hom.toNatIso (f.naturality g₁.op.toLoc)).app w
    let _ := hIso.isClosedUnderIsomorphisms ⟨op π₁.U⟩
    exact (P.prop ⟨op π₁.U⟩).prop_of_iso e₂ (h ⟨op π₁.U⟩ z.fst)
  -- Apply fppf locality of `P` to the covering sieve generated by `g₁`.
  refine hloc ((f.app ⟨op T₀⟩).toFunctor.obj w) (Sieve.generate (Presieve.singleton g₁)) hS ?_
  intro T' k hk
  rcases hk with ⟨Z, l, m, hm, rfl⟩
  cases hm
  let _ := hIso.isClosedUnderIsomorphisms ⟨op T'⟩
  have hpull : P.prop ⟨op T'⟩ ((Y.toSchPseudofunctor.map l.op.toLoc).toFunctor.obj
      ((Y.toSchPseudofunctor.map g₁.op.toLoc).toFunctor.obj
        ((f.app ⟨op T₀⟩).toFunctor.obj w))) :=
    P.map_obj h_at_U l.op.toLoc
  exact (P.prop ⟨op T'⟩).prop_of_iso
    ((Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapComp g₁.op.toLoc l.op.toLoc)).app _).symm hpull

end HodgeAtoms.Stack
