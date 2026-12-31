module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.module_section_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.adj_map_laws

public section
open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack
universe w

variable {D : Type w} [SmallCategory D] {J : GrothendieckTopology D}
  {A B : Sheaf J CommRingCat.{w}} (β : A ⟶ B)

set_option backward.isDefEq.respectTransparency false in
/-- The adjoint structure map over the identity acts by the original ring map. -/
theorem ringMap_adjMap_app (V : Dᵒᵖ) (r : A.obj.obj V) :
    let g := ringedToposMorphismOfRingMap β
    (((RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv A B
      g.structureMap).hom.app V).hom r = (β.hom.app V).hom r := by
  intro g
  let adj := RingedToposMorphism.ringedInverseDirectAdjunction (GeometricMorphism.id J)
  have h : g.structureMap = (ringedInverseImage (GeometricMorphism.id J)).map β ≫
      (RingedToposMorphism.id B).structureMap :=
    ((RingedToposMorphism.inverseImageIdentityComparison J).hom.naturality β).symm
  have e := (congrArg (adj.homEquiv A B) h).trans
    (adj.homEquiv_naturality_left β (RingedToposMorphism.id B).structureMap)
  refine (congrArg (fun f => (f.hom.app V).hom r) e).trans ?_
  exact congrArg (fun f => f.hom.app V ((β.hom.app V).hom r))
    (ringedDirectImage_adjMap_laws.1 B)

variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

omit [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- A sectionwise semilinear map commuting with restriction defines a map
to the ordinary pushforward over the identity site. -/
theorem pushforwardOfSections (N : SheafOfModules.{w} (ringCatSheaf A))
    (M : SheafOfModules.{w} (ringCatSheaf B))
    (e : ∀ V : Dᵒᵖ, N.val.obj V → M.val.obj V)
    (ha : ∀ V x y, e V (x + y) = e V x + e V y)
    (hs : ∀ V (r : (ringCatSheaf A).obj.obj V) x,
      e V (r • x) = (show (ringCatSheaf B).obj.obj V from (β.hom.app V).hom r) • e V x)
    (hn : ∀ V W (f : V ⟶ W) x, e W (N.val.map f x) = M.val.map f (e V x)) :
    let ψ := (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map β ≫
      (Functor.sheafPushforwardContinuousId RingCat.{w} J).inv.app (ringCatSheaf B)
    ∃ m : N ⟶ (SheafOfModules.pushforward.{w} (F := 𝟭 D) ψ).obj M,
      ∀ V x, (m.val.app V).hom x = e V x := by
  intro ψ
  let P := (SheafOfModules.pushforward.{w} (F := 𝟭 D) ψ).obj M
  let m (V : Dᵒᵖ) : N.val.obj V ⟶ P.val.obj V :=
    ModuleCat.ofHom (X := N.val.obj V) (Y := P.val.obj V)
      { toFun := e V
        map_add' := ha V
        map_smul' := hs V }
  refine ⟨⟨⟨m, ?_⟩⟩, fun _ _ => rfl⟩
  intro V W f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact hn V W f

/-- A comparison of the direct image on sheaves of sets with the identity
that induces the given ring map also induces the restriction of scalars map. -/
theorem moduleDirectImage_sectionIso_restrict (g : RingedToposMorphism A B)
    (σ : g.geometric.R ≅ 𝟭 _)
    (hs : ∀ V (r : A.obj.obj V),
      (σ.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj B)).hom.app V
        ((((RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv A B
          g.structureMap).hom.app V).hom r) = (β.hom.app V).hom r)
    (M : SheafOfModules.{w} (ringCatSheaf B)) :
    let ψ := (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map β ≫
      (Functor.sheafPushforwardContinuousId RingCat.{w} J).inv.app (ringCatSheaf B)
    let W := (SheafOfModules.toSheaf (ringCatSheaf B) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M
    ∃ m : (moduleDirectImage g).obj M ⟶ (SheafOfModules.pushforward.{w} (F := 𝟭 D) ψ).obj M,
      ∀ (V : Dᵒᵖ) (x : ((moduleDirectImage g).obj M).val.obj V),
        (m.val.app V).hom x = (σ.hom.app W).hom.app V x := by
  intro ψ W
  let N := (moduleDirectImage g).obj M
  let e (V : Dᵒᵖ) : N.val.obj V → M.val.obj V := (σ.hom.app W).hom.app V
  let δ (V : Dᵒᵖ) := Functor.isoWhiskerRight σ
    (sheafToPresheaf J (Type w) ⋙ (evaluation _ _).obj V)
  refine pushforwardOfSections β N M e ?_ ?_ ?_
  · intro V
    exact moduleDirectImage_sectionIso_add g (X := V.unop) (Y := V.unop)
      (δ V) M (e V) (fun _ => rfl)
  · intro V r x
    exact moduleDirectImage_sectionIso_smul g (X := V.unop) (Y := V.unop)
      (δ V) M r ((β.hom.app V).hom r) (hs V r) (e V) (fun _ => rfl) x
  · intro V W' f x
    exact congrArg (fun k => k x) ((σ.hom.app W).hom.naturality f)

set_option backward.isDefEq.respectTransparency false in
/-- The identity on sections is linear from ringed direct image along a ring
map into the ordinary pushforward along the same map. -/
theorem ringMap_moduleDirectImage_restrict (M : SheafOfModules.{w} (ringCatSheaf B)) :
    let g := ringedToposMorphismOfRingMap β
    let ψ := (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map β ≫
      (Functor.sheafPushforwardContinuousId RingCat.{w} J).inv.app (ringCatSheaf B)
    let u := eqToIso (moduleDirectImage_comp_underlying g)
    ∃ m : (moduleDirectImage g).obj M ⟶ (SheafOfModules.pushforward.{w} (F := 𝟭 D) ψ).obj M,
      ∀ (V : Dᵒᵖ) (x : ((moduleDirectImage g).obj M).val.obj V),
        (m.val.app V).hom x = (u.hom.app M).hom.app V x := by
  intro g ψ u
  obtain ⟨m, hm⟩ := moduleDirectImage_sectionIso_restrict β g (Iso.refl _)
    (ringMap_adjMap_app β) M
  exact ⟨m, fun V x => (hm V x).trans rfl⟩

end HodgeAtoms.Stack
