module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism_public.f_u
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.hom_presheaf_is_sheaf
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.derived_picard_scalar_extension.type_sheafification_preservesFiniteLimits
import TauCeti.CategoryTheory.Limits.Shapes.Products

public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w

namespace HodgeAtoms.Stack

/-- The inverse image of the geometric morphism induced by a covering-flat functor
`u` is faithful, provided `u` also reflects covering sieves: a sieve whose coproduct
comparison `∐ u(d) → u(c)`, indexed by all arrows `d ⟶ c` in the sieve with components
`u(a)`, is an epimorphism is already `J`-covering. Together with the epimorphic
comparison for every `J`-covering sieve and the epimorphic canonical map
`∐ u(c) → 1` over all objects `c`, this says two maps of `J`-sheaves of types that
become equal in `Sheaf K (Type w)` were already equal. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.f_u_faithful"]
theorem f_u_faithful
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (u : C ⥤ Sheaf K (Type w))
    [HasBinaryProducts C] [HasPullbacks C]
    [PreservesLimitsOfShape (Discrete WalkingPair) u]
    [PreservesLimitsOfShape WalkingCospan u]
    (h_sieve : ∀ (c : C) (S : Sieve c), S ∈ J c →
      Epi (Sigma.desc fun (i : Σ d : C, { a : d ⟶ c // S.arrows a }) => u.map i.2.1))
    (h_reflect : ∀ (c : C) (S : Sieve c),
      Epi (Sigma.desc fun (i : Σ d : C, { a : d ⟶ c // S.arrows a }) => u.map i.2.1) →
      S ∈ J c)
    [Epi (Sigma.desc fun c : C => terminal.from (u.obj c))] :
    (f_u J K u h_sieve).L.Faithful := by
  classical
  let L0 : (Cᵒᵖ ⥤ Type w) ⥤ Sheaf K (Type w) := uliftYoneda.{w}.leftKanExtension u
  let uyNat : (yoneda ⋙ L0) ≅ u :=
    (Functor.isoWhiskerRight (uliftYonedaIsoYoneda.{w, w} (C := C)).symm L0) ≪≫
      Presheaf.isExtensionAlongULiftYoneda.{w} u
  have hLmap : ∀ {X Y : Sheaf J (Type w)} (f : X ⟶ Y),
      (f_u J K u h_sieve).L.map f =
        L0.map ((sheafToPresheaf J (Type w)).map f) := by
    intro X Y f
    rfl
  haveI : PreservesFiniteLimits (f_u J K u h_sieve).L :=
    (f_u J K u h_sieve).preservesFiniteLimits
  refine ⟨?_⟩
  intro X Y f g hfg
  have hLι : IsIso ((f_u J K u h_sieve).L.map (equalizer.ι f g)) := by
    haveI : IsIso (equalizer.ι ((f_u J K u h_sieve).L.map f)
        ((f_u J K u h_sieve).L.map g)) := equalizer.ι_of_eq hfg
    have h := PreservesEqualizer.iso_inv_ι (f_u J K u h_sieve).L f g
    haveI : IsIso ((PreservesEqualizer.iso (f_u J K u h_sieve).L f g).inv ≫
        (f_u J K u h_sieve).L.map (equalizer.ι f g)) := h.symm ▸ inferInstance
    exact IsIso.of_isIso_comp_left (PreservesEqualizer.iso (f_u J K u h_sieve).L f g).inv _
  apply (fullyFaithfulSheafToPresheaf J (Type w)).map_injective
  ext ⟨c⟩ x
  -- The sieve of arrows along which the two sections agree.
  let S : Sieve c := Presheaf.equalizerSieve
    (F := (sheafToPresheaf J (Type w)).obj Y) (X := Opposite.op c)
    (((sheafToPresheaf J (Type w)).map f).app (Opposite.op c) x)
    (((sheafToPresheaf J (Type w)).map g).app (Opposite.op c) x)
  have hScover : S ∈ J c := by
    let φ0 : (sheafToPresheaf J (Type w)).obj X ⟶ (sheafToPresheaf J (Type w)).obj Y :=
      (sheafToPresheaf J (Type w)).map f
    let ψ0 : (sheafToPresheaf J (Type w)).obj X ⟶ (sheafToPresheaf J (Type w)).obj Y :=
      (sheafToPresheaf J (Type w)).map g
    let ξ0 : yoneda.obj c ⟶ (sheafToPresheaf J (Type w)).obj X := yonedaEquiv.symm x
    let P0 := pullback (equalizer.ι φ0 ψ0) ξ0
    have hσ : ∀ (d : C) (a : d ⟶ c), S.arrows a →
        ∃ σd : yoneda.obj d ⟶ P0,
          σd ≫ pullback.snd (equalizer.ι φ0 ψ0) ξ0 = yoneda.map a ∧
          (σd ≫ pullback.fst (equalizer.ι φ0 ψ0) ξ0) ≫ equalizer.ι φ0 ψ0 =
            yonedaEquiv.symm (((sheafToPresheaf J (Type w)).obj X).map a.op x) := by
      intro d a ha
      have hnatf : φ0.app (Opposite.op d)
            (((sheafToPresheaf J (Type w)).obj X).map a.op x) =
          ((sheafToPresheaf J (Type w)).obj Y).map a.op (φ0.app (Opposite.op c) x) := by
        have h := ConcreteCategory.congr_hom (φ0.naturality a.op) x
        simpa using h
      have hnatg : ψ0.app (Opposite.op d)
            (((sheafToPresheaf J (Type w)).obj X).map a.op x) =
          ((sheafToPresheaf J (Type w)).obj Y).map a.op (ψ0.app (Opposite.op c) x) := by
        have h := ConcreteCategory.congr_hom (ψ0.naturality a.op) x
        simpa using h
      have ha' : φ0.app (Opposite.op d)
            (((sheafToPresheaf J (Type w)).obj X).map a.op x) =
          ψ0.app (Opposite.op d)
            (((sheafToPresheaf J (Type w)).obj X).map a.op x) := by
        rw [hnatf, hnatg]
        exact ha
      have hmaps : yonedaEquiv.symm
            (((sheafToPresheaf J (Type w)).obj X).map a.op x) ≫ φ0 =
          yonedaEquiv.symm
            (((sheafToPresheaf J (Type w)).obj X).map a.op x) ≫ ψ0 := by
        rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right, ha']
      refine ⟨pullback.lift
        (equalizer.lift (yonedaEquiv.symm
          (((sheafToPresheaf J (Type w)).obj X).map a.op x)) hmaps)
        (yoneda.map a) ?_, pullback.lift_snd _ _ _, ?_⟩
      · show equalizer.lift (yonedaEquiv.symm
            (((sheafToPresheaf J (Type w)).obj X).map a.op x)) hmaps ≫
            equalizer.ι φ0 ψ0 = yoneda.map a ≫ yonedaEquiv.symm x
        rw [equalizer.lift_ι, yonedaEquiv_symm_naturality_left]
      · rw [pullback.lift_fst, equalizer.lift_ι]
    choose σf hσsnd hσfst using hσ
    have hπiso : IsIso (L0.map (pullback.snd (equalizer.ι φ0 ψ0) ξ0) ≫
        uyNat.hom.app c) := by
      haveI : PreservesFiniteLimits (presheafToSheaf J (Type w)) :=
        HodgeAtoms.Stack.typeSheafification_preservesFiniteLimits J
      let adj0 : L0 ⊣ Presheaf.restrictedULiftYoneda.{w} u :=
        Presheaf.restrictedULiftYonedaAdjunction (L := L0)
          (uliftYoneda.{w}.leftKanExtensionUnit u)
      let R_J : Sheaf K (Type w) ⥤ Sheaf J (Type w) :=
        ObjectProperty.lift (Presheaf.IsSheaf J (A := Type w))
          (Presheaf.restrictedYoneda u)
          (fun G => HodgeAtoms.hom_presheaf_is_sheaf K J u h_sieve G)
      let isoR : Presheaf.restrictedULiftYoneda.{w} u ≅
          R_J ⋙ sheafToPresheaf J (Type w) :=
        Functor.isoWhiskerRight (uliftYonedaIsoYoneda.{w, w} (C := Sheaf K (Type w)))
          ((Functor.whiskeringLeft Cᵒᵖ (Sheaf K (Type w))ᵒᵖ (Type w)).obj u.op)
      let adjHom : L0 ⊣ R_J ⋙ sheafToPresheaf J (Type w) := adj0.ofNatIsoRight isoR
      have hunitiso : ∀ Q : Cᵒᵖ ⥤ Type w,
          IsIso (L0.map ((sheafificationAdjunction J (Type w)).unit.app Q)) :=
        fun Q => Adjunction.isIso_map_unit_of_isLeftAdjoint_comp
          (sheafificationAdjunction J (Type w)) adjHom
      let eIso0 : (sheafToPresheaf J (Type w)).obj (equalizer f g) ≅ equalizer φ0 ψ0 :=
        PreservesEqualizer.iso (sheafToPresheaf J (Type w)) f g
      have heIsoι : eIso0.hom ≫ equalizer.ι φ0 ψ0 =
          (sheafToPresheaf J (Type w)).map (equalizer.ι f g) := by
        simp only [eIso0, PreservesEqualizer.iso_hom]
        exact equalizerComparison_comp_π f g (sheafToPresheaf J (Type w))
      have heIsoinv : eIso0.inv ≫ (sheafToPresheaf J (Type w)).map (equalizer.ι f g) =
          equalizer.ι φ0 ψ0 := by
        rw [← heIsoι, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      let εF : (presheafToSheaf J (Type w)).obj ((sheafToPresheaf J (Type w)).obj X) ≅ X :=
        asIso ((sheafificationAdjunction J (Type w)).counit.app X)
      let εE : (presheafToSheaf J (Type w)).obj (equalizer φ0 ψ0) ≅ equalizer f g :=
        ((presheafToSheaf J (Type w)).mapIso eIso0.symm) ≪≫
          asIso ((sheafificationAdjunction J (Type w)).counit.app (equalizer f g))
      have hεsq : εE.hom ≫ equalizer.ι f g =
          (presheafToSheaf J (Type w)).map (equalizer.ι φ0 ψ0) ≫ εF.hom := by
        have hnat := (sheafificationAdjunction J (Type w)).counit.naturality
          (equalizer.ι f g)
        simp only [Functor.comp_map, Functor.id_map, asIso_hom] at hnat
        simp only [εE, εF, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_hom,
          Category.assoc]
        rw [← hnat, ← Category.assoc, ← (presheafToSheaf J (Type w)).map_comp, heIsoinv]
      have hLι0 : IsIso ((f_u J K u h_sieve).L.map
          ((presheafToSheaf J (Type w)).map (equalizer.ι φ0 ψ0))) := by
        haveI := hLι
        have h := congrArg (f_u J K u h_sieve).L.map hεsq
        simp only [Functor.map_comp] at h
        haveI : IsIso ((f_u J K u h_sieve).L.map εE.hom ≫
            (f_u J K u h_sieve).L.map (equalizer.ι f g)) := by infer_instance
        haveI : IsIso ((f_u J K u h_sieve).L.map
              ((presheafToSheaf J (Type w)).map (equalizer.ι φ0 ψ0)) ≫
            (f_u J K u h_sieve).L.map εF.hom) := by
          rw [← h]
          infer_instance
        exact IsIso.of_isIso_comp_right _ ((f_u J K u h_sieve).L.map εF.hom)
      have hpba : IsPullback
          ((presheafToSheaf J (Type w)).map
            (pullback.fst (equalizer.ι φ0 ψ0) ξ0))
          ((presheafToSheaf J (Type w)).map
            (pullback.snd (equalizer.ι φ0 ψ0) ξ0))
          ((presheafToSheaf J (Type w)).map (equalizer.ι φ0 ψ0))
          ((presheafToSheaf J (Type w)).map ξ0) :=
        (IsPullback.of_hasPullback (equalizer.ι φ0 ψ0) ξ0).map _
      have hLsnd : IsIso ((f_u J K u h_sieve).L.map
          ((presheafToSheaf J (Type w)).map
            (pullback.snd (equalizer.ι φ0 ψ0) ξ0))) := by
        haveI := hLι0
        haveI : IsIso ((f_u J K u h_sieve).L.map
            (pullback.snd ((presheafToSheaf J (Type w)).map (equalizer.ι φ0 ψ0))
              ((presheafToSheaf J (Type w)).map ξ0))) :=
          ((IsPullback.of_hasPullback _ _).map (f_u J K u h_sieve).L).isIso_snd_of_isIso
        have hcomp : (f_u J K u h_sieve).L.map
              ((presheafToSheaf J (Type w)).map
                (pullback.snd (equalizer.ι φ0 ψ0) ξ0)) =
            (f_u J K u h_sieve).L.map hpba.isoPullback.hom ≫
              (f_u J K u h_sieve).L.map
                (pullback.snd ((presheafToSheaf J (Type w)).map (equalizer.ι φ0 ψ0))
                  ((presheafToSheaf J (Type w)).map ξ0)) := by
          rw [← (f_u J K u h_sieve).L.map_comp, hpba.isoPullback_hom_snd]
        rw [hcomp]
        infer_instance
      have hcompiso : IsIso (L0.map (pullback.snd (equalizer.ι φ0 ψ0) ξ0) ≫
          L0.map ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj c))) := by
        have hnat := (sheafificationAdjunction J (Type w)).unit.naturality
          (pullback.snd (equalizer.ι φ0 ψ0) ξ0)
        simp only [Functor.id_map, Functor.comp_map] at hnat
        have h2 := congrArg L0.map hnat
        simp only [Functor.map_comp] at h2
        rw [h2]
        haveI : IsIso (L0.map ((sheafificationAdjunction J (Type w)).unit.app P0)) :=
          hunitiso P0
        haveI : IsIso (L0.map ((sheafToPresheaf J (Type w)).map
            ((presheafToSheaf J (Type w)).map
              (pullback.snd (equalizer.ι φ0 ψ0) ξ0)))) := by
          rw [← hLmap]
          exact hLsnd
        infer_instance
      haveI := hcompiso
      haveI : IsIso (L0.map ((sheafificationAdjunction J (Type w)).unit.app
          (yoneda.obj c))) := hunitiso _
      haveI : IsIso (L0.map (pullback.snd (equalizer.ι φ0 ψ0) ξ0)) :=
        IsIso.of_isIso_comp_right _
          (L0.map ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj c)))
      infer_instance
    have hΦepi : Epi (Sigma.desc fun i : Σ d : C, {a : d ⟶ c // S.arrows a} =>
        uyNat.inv.app i.1 ≫ L0.map (σf i.1 i.2.1 i.2.2)) := by
      let adj0 : L0 ⊣ Presheaf.restrictedULiftYoneda.{w} u :=
        Presheaf.restrictedULiftYonedaAdjunction (L := L0)
          (uliftYoneda.{w}.leftKanExtensionUnit u)
      haveI : PreservesColimitsOfSize.{w, w} L0 := adj0.leftAdjoint_preservesColimits
      let dom : (Functor.Elements P0)ᵒᵖ → C := fun e => e.unop.obj.unop
      let ae : ∀ e : (Functor.Elements P0)ᵒᵖ, dom e ⟶ c :=
        fun e => (pullback.snd (equalizer.ι φ0 ψ0) ξ0).app (Opposite.op (dom e)) e.unop.val
      have hnatφ : ∀ {d : C} (a : d ⟶ c),
          φ0.app (Opposite.op d) (((sheafToPresheaf J (Type w)).obj X).map a.op x) =
          ((sheafToPresheaf J (Type w)).obj Y).map a.op (φ0.app (Opposite.op c) x) := by
        intro d a
        have h := ConcreteCategory.congr_hom (φ0.naturality a.op) x
        simpa using h
      have hnatψ : ∀ {d : C} (a : d ⟶ c),
          ψ0.app (Opposite.op d) (((sheafToPresheaf J (Type w)).obj X).map a.op x) =
          ((sheafToPresheaf J (Type w)).obj Y).map a.op (ψ0.app (Opposite.op c) x) := by
        intro d a
        have h := ConcreteCategory.congr_hom (ψ0.naturality a.op) x
        simpa using h
      have hξapp : ∀ {d : C} (a : d ⟶ c), ξ0.app (Opposite.op d) a =
          ((sheafToPresheaf J (Type w)).obj X).map a.op x := by
        intro d a
        have h := ConcreteCategory.congr_hom
          (NatTrans.congr_app
            (yonedaEquiv_symm_naturality_left a ((sheafToPresheaf J (Type w)).obj X) x)
            (Opposite.op d)) (𝟙 d)
        show (yonedaEquiv.symm x).app (Opposite.op d) a = _
        simpa using h
      have hιapp : ∀ e : (Functor.Elements P0)ᵒᵖ,
          (equalizer.ι φ0 ψ0).app (Opposite.op (dom e))
            ((pullback.fst (equalizer.ι φ0 ψ0) ξ0).app (Opposite.op (dom e)) e.unop.val) =
          ((sheafToPresheaf J (Type w)).obj X).map (ae e).op x := by
        intro e
        have h2 : (equalizer.ι φ0 ψ0).app (Opposite.op (dom e))
              ((pullback.fst (equalizer.ι φ0 ψ0) ξ0).app (Opposite.op (dom e)) e.unop.val) =
            ξ0.app (Opposite.op (dom e)) (ae e) :=
          ConcreteCategory.congr_hom
            (NatTrans.congr_app (pullback.condition (f := equalizer.ι φ0 ψ0) (g := ξ0))
              (Opposite.op (dom e))) e.unop.val
        rw [h2]
        exact hξapp (ae e)
      have hae : ∀ e : (Functor.Elements P0)ᵒᵖ, S.arrows (ae e) := by
        intro e
        have heq : φ0.app (Opposite.op (dom e))
              (((sheafToPresheaf J (Type w)).obj X).map (ae e).op x) =
            ψ0.app (Opposite.op (dom e))
              (((sheafToPresheaf J (Type w)).obj X).map (ae e).op x) := by
          rw [← hιapp e]
          have h := ConcreteCategory.congr_hom
            (NatTrans.congr_app (equalizer.condition φ0 ψ0) (Opposite.op (dom e)))
            ((pullback.fst (equalizer.ι φ0 ψ0) ξ0).app (Opposite.op (dom e)) e.unop.val)
          simpa using h
        show ((sheafToPresheaf J (Type w)).obj Y).map (ae e).op (φ0.app (Opposite.op c) x) =
          ((sheafToPresheaf J (Type w)).obj Y).map (ae e).op (ψ0.app (Opposite.op c) x)
        rw [← hnatφ (ae e), ← hnatψ (ae e)]
        exact heq
      have hinjsnd : ∀ e : (Functor.Elements P0)ᵒᵖ,
          (Functor.Elements.yonedaCocone P0).ι.app e ≫
            pullback.snd (equalizer.ι φ0 ψ0) ξ0 = yoneda.map (ae e) := by
        intro e
        rw [Functor.Elements.yonedaCocone_ι_app, yonedaEquiv_symm_naturality_right]
        show yonedaEquiv.symm (ae e) = yoneda.map (ae e)
        apply yonedaEquiv.injective
        simp only [Equiv.apply_symm_apply, yonedaEquiv_yoneda_map]
      have hσeq : ∀ e : (Functor.Elements P0)ᵒᵖ,
          σf (dom e) (ae e) (hae e) = (Functor.Elements.yonedaCocone P0).ι.app e := by
        intro e
        apply pullback.hom_ext
        · apply (cancel_mono (equalizer.ι φ0 ψ0)).mp
          rw [hσfst (dom e) (ae e) (hae e), Category.assoc, pullback.condition,
            ← Category.assoc, hinjsnd e]
          show yonedaEquiv.symm (((sheafToPresheaf J (Type w)).obj X).map (ae e).op x) =
            yoneda.map (ae e) ≫ yonedaEquiv.symm x
          rw [yonedaEquiv_symm_naturality_left]
        · rw [hσsnd (dom e) (ae e) (hae e), hinjsnd e]
      have hcol : IsColimit (L0.mapCocone (Functor.Elements.yonedaCocone P0)) :=
        isColimitOfPreserves L0 (Functor.Elements.isColimitYonedaCocone P0)
      have hΨepi : Epi (Sigma.desc fun e : (Functor.Elements P0)ᵒᵖ =>
          uyNat.inv.app (dom e) ≫ L0.map ((Functor.Elements.yonedaCocone P0).ι.app e)) := by
        refine ⟨?_⟩
        intro Z p q hpq
        apply hcol.hom_ext
        intro j
        rw [Functor.mapCocone_ι_app]
        apply (cancel_epi (uyNat.inv.app (dom j))).mp
        have hj := congrArg (Sigma.ι (fun e : (Functor.Elements P0)ᵒᵖ => u.obj (dom e)) j ≫ ·) hpq
        simp only [← Category.assoc, Sigma.ι_comp_desc] at hj
        simp only [Category.assoc] at hj
        exact hj
      have hfactΨ : (Sigma.desc fun e : (Functor.Elements P0)ᵒᵖ =>
            uyNat.inv.app (dom e) ≫
              L0.map ((Functor.Elements.yonedaCocone P0).ι.app e)) =
          (Sigma.desc fun e : (Functor.Elements P0)ᵒᵖ =>
            Sigma.ι (fun i : Σ d : C, {a : d ⟶ c // S.arrows a} => u.obj i.1)
              ⟨dom e, ae e, hae e⟩) ≫
          (Sigma.desc fun i : Σ d : C, {a : d ⟶ c // S.arrows a} =>
            uyNat.inv.app i.1 ≫ L0.map (σf i.1 i.2.1 i.2.2)) := by
        apply Sigma.hom_ext
        intro e
        simp only [← Category.assoc, Sigma.ι_comp_desc]
        rw [hσeq e]
      haveI : Epi ((Sigma.desc fun e : (Functor.Elements P0)ᵒᵖ =>
            Sigma.ι (fun i : Σ d : C, {a : d ⟶ c // S.arrows a} => u.obj i.1)
              ⟨dom e, ae e, hae e⟩) ≫
          (Sigma.desc fun i : Σ d : C, {a : d ⟶ c // S.arrows a} =>
            uyNat.inv.app i.1 ≫ L0.map (σf i.1 i.2.1 i.2.2))) := hfactΨ.symm ▸ hΨepi
      refine ⟨?_⟩
      intro Z p q hpq
      apply (cancel_epi ((Sigma.desc fun e : (Functor.Elements P0)ᵒᵖ =>
            Sigma.ι (fun i : Σ d : C, {a : d ⟶ c // S.arrows a} => u.obj i.1)
              ⟨dom e, ae e, hae e⟩) ≫
          (Sigma.desc fun i : Σ d : C, {a : d ⟶ c // S.arrows a} =>
            uyNat.inv.app i.1 ≫ L0.map (σf i.1 i.2.1 i.2.2)))).mp
      simp only [Category.assoc, hpq]
    have hmS : Epi (Sigma.desc fun i : Σ d : C, {a : d ⟶ c // S.arrows a} =>
        u.map i.2.1) := by
      have hfact : (Sigma.desc fun i : Σ d : C, {a : d ⟶ c // S.arrows a} =>
            uyNat.inv.app i.1 ≫ L0.map (σf i.1 i.2.1 i.2.2)) ≫
          (L0.map (pullback.snd (equalizer.ι φ0 ψ0) ξ0) ≫ uyNat.hom.app c) =
          Sigma.desc fun i : Σ d : C, {a : d ⟶ c // S.arrows a} => u.map i.2.1 := by
        apply Sigma.hom_ext
        intro i
        simp only [← Category.assoc, Sigma.ι_comp_desc]
        simp only [Category.assoc]
        rw [← Category.assoc (L0.map (σf i.1 i.2.1 i.2.2))
          (L0.map (pullback.snd (equalizer.ι φ0 ψ0) ξ0)) (uyNat.hom.app c),
          ← L0.map_comp, hσsnd i.1 i.2.1 i.2.2]
        rw [show L0.map (yoneda.map i.2.1) ≫ uyNat.hom.app c =
            uyNat.hom.app i.1 ≫ u.map i.2.1 from uyNat.hom.naturality i.2.1]
        rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
      rw [← hfact]
      haveI := hΦepi
      haveI := hπiso
      infer_instance
    exact h_reflect c S hmS
  exact ((isSheaf_iff_isSheaf_of_type J Y.obj).mp Y.property S hScover).isSeparatedFor.ext
    fun _ k hk => hk

end HodgeAtoms.Stack
