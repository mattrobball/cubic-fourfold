module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules_public.associatedSheafFunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.SectionwiseLocallyQuasiIso

public section

open CategoryTheory Limits Opposite

namespace HodgeAtoms.Stack

universe v

/-- On a small ringed site with a terminal object `T` and a covering basis predicate `A`, if the
canonical comparison from the tensor presheaf (the pullback along the constant-ring counit of the
constant presheaf on the sections at `T`) to a sheaf of modules `F` is bijective at every basis
object, then the component at every basis object of the counit of the associated sheaf adjunction
at `F` is an isomorphism. The comparison component at an object `Y` is the component of the counit
of the pullback-pushforward adjunction along the counit of the constant presheaf adjunction. -/
@[blueprint "counit_app_bijective_of_tensor_comparison_affine"]
theorem counitApp_bijective_of_tensorComparison_bijective
    {C : Type v} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{v}) {T : C} (hT : IsTerminal T)
    [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    (A : C → Prop)
    (hbasis : ∀ Z : C, Sieve.generate (fun W' _ => A W') ∈ J Z)
    (F : SheafOfModules.{v} R)
    (hc : ∀ (adj₁ : PresheafOfModules.constFunctor
        (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))) ⊣
        PresheafOfModules.evaluation ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))) (op T))
      (Y : C), A Y → Function.Bijective
      (((adj₁.comp (PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C)
          ((constantPresheafAdj RingCat.{v} hT).counit.app R.obj))).counit.app F.val).app
        (op Y)))
    (Y : C) (hY : A Y) :
    IsIso (((associatedSheafAdjunction R hT).counit.app F).val.app (op Y)) := by
  classical
  let φ := (constantPresheafAdj RingCat.{v} hT).counit.app R.obj
  let S_ring : Cᵒᵖ ⥤ RingCat.{v} := (Functor.const Cᵒᵖ).obj (R.obj.obj (op T))
  let cS : Cocone S_ring := Cocone.mk (R.obj.obj (op T)) (𝟙 S_ring)
  let adj₂ := PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φ
  let adj₁ : PresheafOfModules.constFunctor cS ⊣
      PresheafOfModules.evaluation S_ring (op T) :=
    Adjunction.mkOfHomEquiv
      { homEquiv := fun M N =>
          { toFun := fun f => f.app (op T)
            invFun := fun g =>
              { app := fun W => g ≫ N.map (hT.from W.unop).op
                naturality := fun {W₁ W₂} u => by
                  ext x
                  have hcomp := PresheafOfModules.map_comp_apply N (hT.from W₁.unop).op u (g x)
                  have hcongr := PresheafOfModules.map_apply_congr (R := S_ring) (M := N)
                    (congrArg Quiver.Hom.op (hT.hom_ext (u.unop ≫ hT.from W₁.unop) (hT.from W₂.unop))) (g x)
                  exact hcongr.symm.trans hcomp }
            left_inv := fun f => by
              apply PresheafOfModules.hom_ext
              intro W
              apply ModuleCat.hom_ext
              apply LinearMap.ext
              intro x
              have hnat := LinearMap.congr_fun
                (congrArg ModuleCat.Hom.hom (f.naturality (hT.from W.unop).op)) x
              exact hnat.symm
            right_inv := fun g => by
              ext x
              have h1 : (hT.from T).op = 𝟙 (op T) := congrArg Quiver.Hom.op (hT.hom_ext _ _)
              have hcongr := PresheafOfModules.map_apply_congr (R := S_ring) (M := N) h1 (g x)
              have hid : N.map (𝟙 (op T)) (g x) = g x := by
                rw [N.map_id]
                rfl
              exact hcongr.trans hid }
        homEquiv_naturality_left_symm := fun {M₁ M₂ N} f g => by
          apply PresheafOfModules.hom_ext
          intro W
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          rfl
        homEquiv_naturality_right := fun {M N₁ N₂} f g => rfl }
  let cMod := (adj₁.comp adj₂).counit.app F.val
  let Q : PresheafOfModules.{v} R.obj :=
    (PresheafOfModules.constFunctor cS ⋙ PresheafOfModules.pullback (F := 𝟭 C) φ).obj
      ((PresheafOfModules.pushforward (F := 𝟭 C) φ ⋙
        PresheafOfModules.evaluation S_ring (op T)).obj F.val)
  let Q0 : PresheafOfModules.{v} R.obj :=
    (PresheafOfModules.pullback (F := 𝟭 C) φ).obj
      ((PresheafOfModules.constFunctor cS).obj (F.val.obj (op T)))
  have hφT : (φ.app (op T)).hom = RingHom.id _ := by
    rw [constantPresheafAdj_counit_app_app, show hT.from T = 𝟙 T from hT.hom_ext _ _,
      op_id, R.obj.map_id]
    rfl
  let eT := (ModuleCat.restrictScalarsId' (φ.app (op T)).hom hφT).app (F.val.obj (op T))
  let tr : Q0 ⟶ Q :=
    (PresheafOfModules.pullback (F := 𝟭 C) φ).map ((PresheafOfModules.constFunctor cS).map eT.inv)
  have htriso : IsIso tr :=
    inferInstanceAs (IsIso ((PresheafOfModules.pullback (F := 𝟭 C) φ).map
      ((PresheafOfModules.constFunctor cS).map eT.inv)))
  let cMod0 : Q0 ⟶ F.val := tr ≫ cMod
  have hc0 : ∀ (Z : C), A Z → Function.Bijective (cMod0.app (op Z)) := by
    intro Z hZ
    haveI := htriso
    have hbijtr : Function.Bijective (tr.app (op Z)) :=
      (ConcreteCategory.isIso_iff_bijective _).mp
        (inferInstanceAs (IsIso ((PresheafOfModules.evaluation R.obj (op Z)).map tr)))
    have hcZ : Function.Bijective (cMod.app (op Z)) := by exact hc adj₁ Z hZ
    have happ : cMod0.app (op Z) = tr.app (op Z) ≫ cMod.app (op Z) := rfl
    rw [happ]
    exact hcZ.comp hbijtr
  have hinj : Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf R.obj).map cMod0) := by
    refine ⟨?_⟩
    intro X x y h
    refine J.superset_covering ?_ (hbasis X.unop)
    intro W' g hg
    obtain ⟨W'', a, b, ha, rfl⟩ := hg
    have key : cMod0.app (op W'') (Q0.map b.op x) = cMod0.app (op W'') (Q0.map b.op y) := by
      have e1 : cMod0.app (op W'') (Q0.map b.op x) =
          F.val.map b.op (cMod0.app X x) :=
        NatTrans.naturality_apply ((PresheafOfModules.toPresheaf R.obj).map cMod0) b.op x
      have e2 : cMod0.app (op W'') (Q0.map b.op y) =
          F.val.map b.op (cMod0.app X y) :=
        NatTrans.naturality_apply ((PresheafOfModules.toPresheaf R.obj).map cMod0) b.op y
      rw [e1, e2]
      exact congrArg (F.val.map b.op) h
    have hxy : Q0.map b.op x = Q0.map b.op y := (hc0 W'' ha).1 key
    simp only [Presheaf.equalizerSieve_apply, op_comp, Functor.map_comp,
      ConcreteCategory.comp_apply]
    exact congrArg (Q0.map a.op) hxy
  have hsurj : Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf R.obj).map cMod0) := by
    refine ⟨?_⟩
    intro U s
    refine J.superset_covering ?_ (hbasis U)
    intro W' g hg
    obtain ⟨W'', a, b, ha, rfl⟩ := hg
    obtain ⟨t, ht⟩ := (hc0 W'' ha).2 (F.val.map b.op s)
    refine ⟨Q0.map a.op t, ?_⟩
    have e1 : cMod0.app (op W') (Q0.map a.op t) =
        F.val.map a.op (cMod0.app (op W'') t) :=
      NatTrans.naturality_apply ((PresheafOfModules.toPresheaf R.obj).map cMod0) a.op t
    simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    show cMod0.app (op W') (Q0.map a.op t) = F.val.map a.op (F.val.map b.op s)
    rw [e1, ht]
  have hsheafiso : IsIso ((PresheafOfModules.sheafification (𝟙 R.obj)).map cMod0) :=
    Stacks.Root.PresheafOfModules.isIso_sheafification_map_of_isLocallyBijective (𝟙 R.obj) cMod0 hinj hsurj
  have hunitapply : ∀ (M : PresheafOfModules.{v} R.obj) (x : M.obj (op Y)),
      (((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app M).app (op Y)) x =
        (CategoryTheory.toSheafify J M.presheaf).app (op Y) x :=
    fun M x => rfl
  have hrestrictapply : ∀ {P Qd : SheafOfModules.{v} R} (u : P ⟶ Qd)
      (x : (((PresheafOfModules.restrictScalars (𝟙 R.obj)).obj P.val).obj (op Y))),
      ((((PresheafOfModules.restrictScalars (𝟙 R.obj)).map ((SheafOfModules.forget R).map u)).app
        (op Y)) x) =
        ((SheafOfModules.forget R).map u).app (op Y) x :=
    fun u x => rfl
  have hnatgen : ∀ {P Qd : PresheafOfModules.{v} R.obj} (f : P ⟶ Qd) (x : P.obj (op Y)),
      (((PresheafOfModules.sheafification (𝟙 R.obj)).map f).val.app (op Y))
        ((CategoryTheory.toSheafify J P.presheaf).app (op Y) x) =
        (CategoryTheory.toSheafify J Qd.presheaf).app (op Y) (f.app (op Y) x) := by
    intro P Qd f x
    have h := congrFun (congrArg (fun g => g.app (op Y))
      ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.naturality f)) x
    simp only [PresheafOfModules.comp_app, ConcreteCategory.comp_apply, Functor.id_map,
      Functor.comp_map, hunitapply, hrestrictapply] at h
    exact h.symm
  have htri : ∀ x : F.val.obj (op Y),
      (((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app F).val.app (op Y))
        ((CategoryTheory.toSheafify J F.val.presheaf).app (op Y) x) = x := by
    intro x
    have h := congrFun (congrArg (fun g => g.app (op Y))
      ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).right_triangle_components F)) x
    simp only [PresheafOfModules.comp_app, ConcreteCategory.comp_apply, hunitapply,
      hrestrictapply] at h
    exact h
  have hOfNat : ∀ {F_ : ModuleCat.{v} (R.obj.obj (op T)) ⥤ SheafOfModules.{v} R}
      {G H : SheafOfModules.{v} R ⥤ ModuleCat.{v} (R.obj.obj (op T))} (adj : F_ ⊣ G)
      (iso : G ≅ H) (X : SheafOfModules.{v} R),
      (adj.ofNatIsoRight iso).counit.app X = F_.map (iso.inv.app X) ≫ adj.counit.app X := by
    intro F_ G H adj iso X
    apply ((adj.ofNatIsoRight iso).homEquiv _ _).injective
    rw [show (adj.ofNatIsoRight iso).homEquiv _ _ ((adj.ofNatIsoRight iso).counit.app X) =
        𝟙 _ from by
          rw [← Adjunction.homEquiv_symm_id]
          exact Equiv.apply_symm_apply _ _,
      Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.homEquiv_naturality_left,
      show adj.homEquiv _ _ (adj.counit.app X) = 𝟙 _ from by
        rw [← Adjunction.homEquiv_symm_id]
        exact Equiv.apply_symm_apply _ _]
    simp
  have htrgen : ∀ (g : F.val.obj (op T) ⟶
        (ModuleCat.restrictScalars
          (((constantPresheafAdj RingCat.{v} hT).counit.app R.obj).app (op T)).hom).obj
          (F.val.obj (op T))),
      (∀ x, g x = x) → (PresheafOfModules.pullback (F := 𝟭 C)
          ((constantPresheafAdj RingCat.{v} hT).counit.app R.obj)).map
        ((PresheafOfModules.constFunctor
          (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T)))))).map g) =
        tr := by
    intro g hg
    have hge : g = eT.inv := by
      ext x
      rw [hg x]
      rfl
    rw [hge]
    rfl
  have hfact : ∀ q : Q0.obj (op Y),
      (((associatedSheafAdjunction R hT).counit.app F).val.app (op Y))
        ((PresheafOfModules.toSheafify (𝟙 R.obj)
          (CategoryTheory.toSheafify J Q0.presheaf)).app (op Y) q) =
        cMod0.app (op Y) q := by
    intro q
    have hcounitval : ((associatedSheafAdjunction R hT).counit.app F).val =
        (((PresheafOfModules.sheafification (𝟙 R.obj)).map tr) ≫
          ((PresheafOfModules.sheafification (𝟙 R.obj)).map cMod) ≫
            (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app F).val := by
      unfold associatedSheafAdjunction
      rw [hOfNat]
      simp only [Adjunction.comp_counit_app, Functor.comp_map, ← Functor.map_comp]
      erw [htrgen]
      · rfl
      · intro x
        rfl
    rw [hcounitval]
    show (((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app F).val.app (op Y))
        ((((PresheafOfModules.sheafification (𝟙 R.obj)).map cMod).val.app (op Y))
          ((((PresheafOfModules.sheafification (𝟙 R.obj)).map tr).val.app (op Y))
            ((CategoryTheory.toSheafify J Q0.presheaf).app (op Y) q))) =
      cMod0.app (op Y) q
    have e1 := hnatgen tr q
    have e2 := hnatgen (P := Q) cMod (tr.app (op Y) q)
    have e3 : (((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app F).val.app
        (op Y))
        ((CategoryTheory.toSheafify J
          ((𝟭 (PresheafOfModules R.obj)).obj F.val).presheaf).app (op Y)
          (cMod.app (op Y) (tr.app (op Y) q))) =
        cMod.app (op Y) (tr.app (op Y) q) :=
      htri _
    rw [e1, e2, e3]
    rfl
  have hunitF : Function.Bijective
      ((PresheafOfModules.toSheafify (𝟙 R.obj)
        (CategoryTheory.toSheafify J F.val.presheaf)).app (op Y)) := by
    have hident : PresheafOfModules.toSheafify (𝟙 R.obj)
        (CategoryTheory.toSheafify J F.val.presheaf) =
        (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app F.val := by
      apply (PresheafOfModules.toPresheaf R.obj).map_injective
      rw [PresheafOfModules.toPresheaf_map_toSheafify]
      exact (PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app
        (𝟙 R.obj) F.val).symm
    haveI h2 : IsIso ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app F.val ≫
        ((SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)).map
          ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app F))) := by
      have h : (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app F.val ≫
          ((SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)).map
            ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app F)) =
          𝟙 F.val :=
        (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).right_triangle_components F
      rw [h]
      exact IsIso.id _
    have hg : IsIso ((SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)).map
        ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app F)) := inferInstance
    haveI : IsIso ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app F.val) :=
      @IsIso.of_isIso_comp_right _ _ _ _ _
        ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app F.val)
        ((SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)).map
          ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app F)) hg h2
    rw [hident]
    exact (ConcreteCategory.isIso_iff_bijective _).mp
      (inferInstanceAs (IsIso ((PresheafOfModules.evaluation R.obj (op Y)).map
        ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app F.val))))
  have hnat : ∀ q : Q0.obj (op Y),
      (((PresheafOfModules.sheafification (𝟙 R.obj)).map cMod0).val.app (op Y))
        ((PresheafOfModules.toSheafify (𝟙 R.obj)
          (CategoryTheory.toSheafify J Q0.presheaf)).app (op Y) q) =
        ((PresheafOfModules.toSheafify (𝟙 R.obj)
          (CategoryTheory.toSheafify J F.val.presheaf)).app (op Y)) (cMod0.app (op Y) q) := by
    intro q
    exact hnatgen cMod0 q
  have hunit : Function.Bijective
      ((PresheafOfModules.toSheafify (𝟙 R.obj)
        (CategoryTheory.toSheafify J Q0.presheaf)).app (op Y)) := by
    haveI := hsheafiso
    haveI : IsIso (((PresheafOfModules.sheafification (𝟙 R.obj)).map cMod0).val) :=
      inferInstanceAs (IsIso ((SheafOfModules.forget R).map
        ((PresheafOfModules.sheafification (𝟙 R.obj)).map cMod0)))
    have hbij1 : Function.Bijective
        (((PresheafOfModules.sheafification (𝟙 R.obj)).map cMod0).val.app (op Y)) :=
      (ConcreteCategory.isIso_iff_bijective _).mp
        (inferInstanceAs (IsIso ((PresheafOfModules.evaluation R.obj (op Y)).map
          (((PresheafOfModules.sheafification (𝟙 R.obj)).map cMod0).val))))
    have hcomp : Function.Bijective (fun q => (((PresheafOfModules.sheafification (𝟙 R.obj)).map
        cMod0).val.app (op Y))
        ((PresheafOfModules.toSheafify (𝟙 R.obj)
          (CategoryTheory.toSheafify J Q0.presheaf)).app (op Y) q)) := by
      have hfun : (fun q => (((PresheafOfModules.sheafification (𝟙 R.obj)).map cMod0).val.app
          (op Y))
          ((PresheafOfModules.toSheafify (𝟙 R.obj)
            (CategoryTheory.toSheafify J Q0.presheaf)).app (op Y) q)) =
          (fun q => ((PresheafOfModules.toSheafify (𝟙 R.obj)
            (CategoryTheory.toSheafify J F.val.presheaf)).app (op Y)) (cMod0.app (op Y) q)) :=
        funext hnat
      rw [hfun]
      exact hunitF.comp (hc0 Y hY)
    exact (Function.Bijective.of_comp_iff' hbij1 _).mp hcomp
  have hb : Function.Bijective (((associatedSheafAdjunction R hT).counit.app F).val.app (op Y)) := by
    have hcomp : Function.Bijective (fun q =>
        (((associatedSheafAdjunction R hT).counit.app F).val.app (op Y))
          ((PresheafOfModules.toSheafify (𝟙 R.obj)
            (CategoryTheory.toSheafify J Q0.presheaf)).app (op Y) q)) := by
      have hfun : (fun q => (((associatedSheafAdjunction R hT).counit.app F).val.app (op Y))
          ((PresheafOfModules.toSheafify (𝟙 R.obj)
            (CategoryTheory.toSheafify J Q0.presheaf)).app (op Y) q)) =
          fun q => cMod0.app (op Y) q := funext hfact
      rw [hfun]
      exact hc0 Y hY
    exact (Function.Bijective.of_comp_iff _ hunit).mp hcomp
  exact (ConcreteCategory.isIso_iff_bijective _).mpr hb

end HodgeAtoms.Stack
