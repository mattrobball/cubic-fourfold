module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.Localization
public import Mathlib.CategoryTheory.Sites.Sheafification

public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite

namespace HodgeAtoms.Stack

universe u v w

/-- Set-valued sheafification with the locally bijective criterion preserves finite limits. -/
@[blueprint "type_sheafification_preservesFiniteLimits"]
theorem typeSheafification_preservesFiniteLimits
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)] :
    PreservesFiniteLimits (presheafToSheaf J (Type w)) := by
  refine ⟨fun K _ _ => ?_⟩
  constructor
  intro F
  constructor
  intro Cn hCn
  -- The mapped limit cone in presheaves, for the sheafification comparison.
  have hE : IsLimit ((sheafToPresheaf J (Type w)).mapCone
      (limit.cone (F ⋙ presheafToSheaf J (Type w)))) :=
    isLimitOfPreserves _ (limit.isLimit _)
  have hQ : Presheaf.IsSheaf J (limit (F ⋙ presheafToSheaf J (Type w))).obj :=
    Sheaf.isSheaf_of_isLimit (F ⋙ presheafToSheaf J (Type w)) _ hE
  -- The cone map from the limit presheaf to the underlying presheaf of the limit sheaf.
  let α : F ⟶ (F ⋙ presheafToSheaf J (Type w)) ⋙ sheafToPresheaf J (Type w) :=
    Functor.whiskerLeft F (toSheafification J (Type w))
  let psi : limit F ⟶ (limit (F ⋙ presheafToSheaf J (Type w))).obj :=
    IsLimit.map (limit.cone F) hE α
  have hpsiPi : ∀ k, psi ≫ ((sheafToPresheaf J (Type w)).mapCone
        (limit.cone (F ⋙ presheafToSheaf J (Type w)))).π.app k
      = (limit.π F k) ≫ CategoryTheory.toSheafify J (F.obj k) := by
    intro k
    exact IsLimit.map_π _ _ _ _
  -- The comparison map, and its legs.
  set γ : (presheafToSheaf J (Type w)).obj (limit F)
      ⟶ limit (F ⋙ presheafToSheaf J (Type w)) :=
    IsLimit.map ((presheafToSheaf J (Type w)).mapCone (limit.cone F))
      (limit.isLimit _) (𝟙 _) with hγdef
  have hγπ : ∀ k, γ ≫ limit.π (F ⋙ presheafToSheaf J (Type w)) k
      = (presheafToSheaf J (Type w)).map (limit.π F k) := by
    intro k
    rw [hγdef]
    exact IsLimit.map_π _ _ _ _
  -- Finite intersections of covering sieves cover.
  have hfin : ∀ {ι : Type} [Fintype ι] (U : C) (g : ι → Sieve U),
      (∀ k, g k ∈ J U) → Finset.univ.inf g ∈ J U := by
    intro ι _ U g hg
    have h1 : ∀ (s : Finset ι), (∀ k ∈ s, g k ∈ J U) → s.inf g ∈ J U := by
      intro s
      classical
      induction s using Finset.induction with
      | empty =>
        intro _
        exact J.top_mem U
      | @insert a s has ih =>
        intro hs
        rw [Finset.inf_insert]
        exact J.intersection_covering
          (hs a (Finset.mem_insert_self a s))
          (ih (fun k hk => hs k (Finset.mem_insert_of_mem hk)))
    exact h1 Finset.univ (fun k _ => hg k)
  -- Membership in a finite infimum of sieves.
  have hmem : ∀ {ι : Type} [Fintype ι] {U Y : C} (s : Finset ι) (g : ι → Sieve U)
      (f : Y ⟶ U), (s.inf g) f ↔ ∀ k ∈ s, g k f := by
    intro ι _ U Y s g f
    classical
    induction s using Finset.induction with
    | empty =>
      show (⊤ : Sieve U) f ↔ _
      exact ⟨fun _ _ hk => (Finset.notMem_empty _ hk).elim, fun _ => trivial⟩
    | @insert a s has ih =>
      rw [Finset.inf_insert]
      constructor
      · intro h
        obtain ⟨hga, hs⟩ := h
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact hga
        · exact ih.mp hs k hk'
      · intro h
        exact ⟨h a (Finset.mem_insert_self a s),
          ih.mpr (fun k hk => h k (Finset.mem_insert_of_mem hk))⟩
  -- The cone map is locally bijective.
  have hW : J.W psi := by
    have hInj : Presheaf.IsLocallyInjective J psi := by
      refine ⟨?_⟩
      intro X x y hxy
      have hcomp : ∀ k, Presheaf.equalizerSieve (F := F.obj k)
          ((limit.π F k).app X x) ((limit.π F k).app X y) ∈ J X.unop := by
        intro k
        have h1 : (CategoryTheory.toSheafify J (F.obj k)).app X ((limit.π F k).app X x)
            = (CategoryTheory.toSheafify J (F.obj k)).app X ((limit.π F k).app X y) := by
          have hhX := congrArg (fun m => m.app X x) (hpsiPi k)
          simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hhX
          rw [hxy] at hhX
          have hhY := congrArg (fun m => m.app X y) (hpsiPi k)
          simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hhY
          exact hhX.symm.trans hhY
        exact Presheaf.equalizerSieve_mem J (CategoryTheory.toSheafify J (F.obj k))
          ((limit.π F k).app X x) ((limit.π F k).app X y) h1
      have hSie : Presheaf.equalizerSieve x y
          = Finset.univ.inf (fun k => Presheaf.equalizerSieve (F := F.obj k)
              ((limit.π F k).app X x) ((limit.π F k).app X y)) := by
        apply Sieve.ext
        intro Z f
        constructor
        · intro hf
          rw [hmem Finset.univ _ _]
          intro k _
          have hEq : (limit F).map f.op x = (limit F).map f.op y := hf
          have hproj := congrArg (fun e => (limit.π F k).app (op Z) e) hEq
          rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at hproj
          exact hproj
        · intro hf
          have hUniv := (hmem Finset.univ _ _).mp hf
          have hcomp' : ∀ k, (F.obj k).map f.op ((limit.π F k).app X x)
              = (F.obj k).map f.op ((limit.π F k).app X y) :=
            fun k => hUniv k (Finset.mem_univ k)
          -- elements agree by componentwise equality (Type limits as sections)
          have hEq : (limit F).map f.op x = (limit F).map f.op y := by
            set EZ := ((evaluation Cᵒᵖ (Type w)).obj (op Z)).mapCone (limit.cone F) with hEZdef
            have hEZ : IsLimit EZ := isLimitOfPreserves _ (limit.isLimit F)
            apply (Types.isLimitEquivSections hEZ).injective
            apply Subtype.ext
            apply funext
            intro k
            rw [Types.isLimitEquivSections_apply, Types.isLimitEquivSections_apply]
            show (limit.π F k).app (op Z) ((limit F).map f.op x)
              = (limit.π F k).app (op Z) ((limit F).map f.op y)
            rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
            exact hcomp' k
          exact hEq
      rw [hSie]
      exact hfin X.unop _ hcomp
    have hSurj : Presheaf.IsLocallySurjective J psi := by
      refine ⟨?_⟩
      intro U s
      -- the components of `s` in the limit of sheafifications
      set E' := (sheafToPresheaf J (Type w)).mapCone
        (limit.cone (F ⋙ presheafToSheaf J (Type w))) with hE'def
      set sk := fun k => (E'.π.app k).app (op U) s with hsk
      -- local preimages of the components
      set S₀ : Sieve U := Finset.univ.inf
        (fun k => Presheaf.imageSieve (CategoryTheory.toSheafify J (F.obj k)) (sk k)) with hS₀
      have hS₀J : S₀ ∈ J U :=
        hfin U _ (fun k => Presheaf.imageSieve_mem J _ _)
      set SC : J.Cover U := ⟨S₀, hS₀J⟩ with hSCdef
      have hmemI : ∀ (I : SC.Arrow) (k : K),
          Presheaf.imageSieve (CategoryTheory.toSheafify J (F.obj k)) (sk k) I.f := by
        intro I k
        have h1 : (Finset.univ.inf
          (fun k => Presheaf.imageSieve (CategoryTheory.toSheafify J (F.obj k)) (sk k))) I.f := I.hf
        exact (hmem Finset.univ _ _).mp h1 k (Finset.mem_univ k)
      -- the family of local preimages over each arrow of `S₀`
      set tI : ∀ (I : SC.Arrow) (k : K), ToType ((F.obj k).obj (op I.Y)) := fun I k =>
        Presheaf.localPreimage (CategoryTheory.toSheafify J (F.obj k)) (sk k) I.f (hmemI I k) with htI
      have htI' : ∀ (I : SC.Arrow) (k : K),
          (CategoryTheory.toSheafify J (F.obj k)).app (op I.Y) (tI I k)
            = ((presheafToSheaf J (Type w)).obj (F.obj k)).obj.map I.f.op (sk k) :=
        fun I k => Presheaf.app_localPreimage _ _ _ _
      -- the refinements where the preimages are compatible
      have hTmem : ∀ (I : SC.Arrow) (x : Σ (k j : K), k ⟶ j),
          Presheaf.equalizerSieve (F := F.obj x.2.1) ((F.map x.2.2).app (op I.Y) (tI I x.1))
            (tI I x.2.1) ∈ J I.Y := by
        intro I x
        obtain ⟨k, j, a⟩ := x
        have e1 : (CategoryTheory.toSheafify J (F.obj j)).app (op I.Y)
            ((F.map a).app (op I.Y) (tI I k))
            = ((presheafToSheaf J (Type w)).obj (F.obj j)).obj.map I.f.op (sk j) := by
          have h3 : (CategoryTheory.sheafifyMap J (F.map a)).app (op U) (sk k) = sk j := by
            exact congrArg (fun m => m.app (op U) s) (Cone.w E' a)
          calc (CategoryTheory.toSheafify J (F.obj j)).app (op I.Y)
                ((F.map a).app (op I.Y) (tI I k))
              = (CategoryTheory.sheafifyMap J (F.map a)).app (op I.Y)
                ((CategoryTheory.toSheafify J (F.obj k)).app (op I.Y) (tI I k)) :=
                congrArg (fun m => m.app (op I.Y) (tI I k))
                  (CategoryTheory.toSheafify_naturality J (F.map a))
          _ = (CategoryTheory.sheafifyMap J (F.map a)).app (op I.Y)
                (((presheafToSheaf J (Type w)).obj (F.obj k)).obj.map I.f.op (sk k)) := by
                rw [htI' I k]
          _ = ((presheafToSheaf J (Type w)).obj (F.obj j)).obj.map I.f.op
                ((CategoryTheory.sheafifyMap J (F.map a)).app (op U) (sk k)) :=
                NatTrans.naturality_apply _ _ _
          _ = ((presheafToSheaf J (Type w)).obj (F.obj j)).obj.map I.f.op (sk j) := by
                rw [h3]
        have e2 : (CategoryTheory.toSheafify J (F.obj j)).app (op I.Y) (tI I j)
            = ((presheafToSheaf J (Type w)).obj (F.obj j)).obj.map I.f.op (sk j) :=
          htI' I j
        exact Presheaf.equalizerSieve_mem J (CategoryTheory.toSheafify J (F.obj j))
          _ _ (e1.trans e2.symm)
      set T : ∀ (I : SC.Arrow), J.Cover I.Y := fun I =>
        ⟨(Finset.univ : Finset (Σ (k j : K), k ⟶ j)).inf (fun x =>
          Presheaf.equalizerSieve (F := F.obj x.2.1) ((F.map x.2.2).app (op I.Y) (tI I x.1))
            (tI I x.2.1)),
        hfin I.Y _ (fun x => hTmem I x)⟩ with hT
      exact J.superset_covering
        (by
        show (↑(SC.bind T) : Sieve U) ≤ Presheaf.imageSieve psi s
        intro W h hh
        have hh' : ∃ (Y : C) (g : W ⟶ Y) (f : Y ⟶ U) (H : S₀ f),
            ((T ⟨Y, f, H⟩ : Sieve Y) g) ∧ g ≫ f = h := hh
        obtain ⟨Y₀, g₀, f₀, H, hg₀, hfac⟩ := hh'
        -- the compatible family of restrictions of the local preimages over `h`
        set I : SC.Arrow := ⟨Y₀, f₀, H⟩ with hIdef
        set fam : ∀ k, ToType ((F.obj k).obj (op W)) :=
          fun k => (F.obj k).map g₀.op (tI I k) with hfam
        have hcompat : ∀ {k j : K} (a : k ⟶ j),
            (F.map a).app (op W) (fam k) = fam j := by
          intro k j a
          have hg' := (hmem Finset.univ _ _).mp hg₀ ⟨k, j, a⟩ (Finset.mem_univ _)
          rw [NatTrans.naturality_apply]
          exact hg'
        set EZ := ((evaluation Cᵒᵖ (Type w)).obj (op W)).mapCone (limit.cone F) with hEZdef
        have hEZ : IsLimit EZ := isLimitOfPreserves _ (limit.isLimit F)
        set th : ToType ((limit F).obj (op W)) :=
          (Types.isLimitEquivSections hEZ).symm ⟨fam, hcompat⟩ with hth
        have hthc : ∀ k, (limit.π F k).app (op W) th = fam k :=
          fun k => Types.isLimitEquivSections_symm_apply hEZ ⟨fam, hcompat⟩ k
        refine ⟨th, ?_⟩
        -- the sheafified family is the restriction of `s` over `h`
        set E''Z := ((evaluation Cᵒᵖ (Type w)).obj (op W)).mapCone E' with hE''Zdef
        have hE''Z : IsLimit E''Z := isLimitOfPreserves _ hE
        apply (Types.isLimitEquivSections hE''Z).injective
        apply Subtype.ext
        apply funext
        intro k
        have hleft : (((limit.π (F ⋙ presheafToSheaf J (Type w)) k)).hom.app (op W))
            (psi.app (op W) th)
            = ((presheafToSheaf J (Type w)).obj (F.obj k)).obj.map h.op (sk k) := by
          have hh := congrArg (fun m => m.app (op W) th) (hpsiPi k)
          simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hh
          -- `hh`: the `E'` leg on `psi.app th` is the component of `th`
          have h1 : (((limit.π (F ⋙ presheafToSheaf J (Type w)) k)).hom).app (op W)
              (psi.app (op W) th)
              = (CategoryTheory.toSheafify J (F.obj k)).app (op W)
                ((limit.π F k).app (op W) th) := hh
          rw [h1, hthc]
          calc (CategoryTheory.toSheafify J (F.obj k)).app (op W)
                ((F.obj k).map g₀.op (tI I k))
              = ((presheafToSheaf J (Type w)).obj (F.obj k)).obj.map g₀.op
                ((CategoryTheory.toSheafify J (F.obj k)).app (op Y₀) (tI I k)) :=
                NatTrans.naturality_apply _ _ _
          _ = ((presheafToSheaf J (Type w)).obj (F.obj k)).obj.map g₀.op
                (((presheafToSheaf J (Type w)).obj (F.obj k)).obj.map f₀.op (sk k)) := by
                rw [htI' I k]
          _ = ((presheafToSheaf J (Type w)).obj (F.obj k)).obj.map h.op (sk k) := by
                show (((presheafToSheaf J (Type w)).obj (F.obj k)).obj.map f₀.op
                    ≫ ((presheafToSheaf J (Type w)).obj (F.obj k)).obj.map g₀.op) (sk k) = _
                rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.op_comp, hfac]
        have hright : (((limit.π (F ⋙ presheafToSheaf J (Type w)) k)).hom.app (op W))
            (((limit (F ⋙ presheafToSheaf J (Type w))).obj.map h.op) s)
            = ((presheafToSheaf J (Type w)).obj (F.obj k)).obj.map h.op (sk k) := by
          have hnat : (((limit.π (F ⋙ presheafToSheaf J (Type w)) k)).hom.app (op W))
              (((limit (F ⋙ presheafToSheaf J (Type w))).obj.map h.op) s)
              = ((presheafToSheaf J (Type w)).obj (F.obj k)).obj.map h.op
                  (((limit.π (F ⋙ presheafToSheaf J (Type w)) k)).hom.app (op U) s) :=
            NatTrans.naturality_apply _ _ _
          rw [hnat, hsk]
          rfl
        rw [Types.isLimitEquivSections_apply, Types.isLimitEquivSections_apply]
        exact hleft.trans hright.symm)
        (SC.bind T).condition
    have := hInj
    have := hSurj
    exact J.W_of_isLocallyBijective psi
  have hLmap : IsIso ((presheafToSheaf J (Type w)).map psi) := (J.W_iff psi).mp hW
  have := hLmap
  have hto : CategoryTheory.toSheafify J (limit F) ≫ γ.hom = psi := by
    set E' := (sheafToPresheaf J (Type w)).mapCone
      (limit.cone (F ⋙ presheafToSheaf J (Type w))) with hE'def
    have legs : ∀ k, (CategoryTheory.toSheafify J (limit F) ≫ γ.hom) ≫ E'.π.app k
        = psi ≫ E'.π.app k := by
      intro k
      rw [Category.assoc]
      show CategoryTheory.toSheafify J (limit F) ≫
        (γ.hom ≫ (limit.π (F ⋙ presheafToSheaf J (Type w)) k).hom) = _
      rw [show γ.hom ≫ (limit.π (F ⋙ presheafToSheaf J (Type w)) k).hom
          = ((presheafToSheaf J (Type w)).map (limit.π F k)).hom from
        congrArg (fun g => g.hom) (hγπ k)]
      show CategoryTheory.toSheafify J (limit F) ≫
        (CategoryTheory.sheafifyMap J (limit.π F k)) = _
      rw [← CategoryTheory.toSheafify_naturality]
      exact (hpsiPi k).symm
    set S : Cone ((F ⋙ presheafToSheaf J (Type w)) ⋙ sheafToPresheaf J (Type w)) :=
      ⟨limit F, ⟨fun k => psi ≫ E'.π.app k, fun a b f => by
        rw [Category.assoc, Cone.w]
        show psi ≫ E'.π.app b = psi ≫ E'.π.app b
        rfl⟩⟩ with hSdef
    have e1 : CategoryTheory.toSheafify J (limit F) ≫ γ.hom = hE.lift S := hE.uniq S _ legs
    have e2 : psi = hE.lift S := hE.uniq S _ (fun k => rfl)
    exact e1.trans e2.symm
  have hγhom : γ.hom = CategoryTheory.sheafifyLift J psi hQ :=
    CategoryTheory.sheafifyLift_unique J psi hQ _ hto
  have hlift : CategoryTheory.sheafifyLift J psi hQ
      = ((presheafToSheaf J (Type w)).map psi
          ≫ (sheafificationAdjunction J (Type w)).counit.app
            (limit (F ⋙ presheafToSheaf J (Type w)))).hom := by
    apply CategoryTheory.sheafifyLift_unique J psi hQ
    show CategoryTheory.toSheafify J (limit F) ≫
      ((CategoryTheory.sheafifyMap J psi)
        ≫ ((sheafificationAdjunction J (Type w)).counit.app
          (limit (F ⋙ presheafToSheaf J (Type w)))).hom) = psi
    rw [← Category.assoc, ← CategoryTheory.toSheafify_naturality,
      Category.assoc, CategoryTheory.sheafificationAdjunction_counit_app_val,
      CategoryTheory.toSheafify_sheafifyLift, Category.comp_id]
  have hγ : IsIso γ := by
    have := fullyFaithfulSheafToPresheaf J (Type w)
    rw [← isIso_iff_of_reflects_iso γ (sheafToPresheaf J (Type w))]
    show IsIso γ.hom
    rw [hγhom, hlift]
    show IsIso ((sheafToPresheaf J (Type w)).map
      ((presheafToSheaf J (Type w)).map psi
        ≫ (sheafificationAdjunction J (Type w)).counit.app
          (limit (F ⋙ presheafToSheaf J (Type w)))))
    infer_instance
  have := hγ
  -- Transport the limit cone along the cone-point iso and the comparison iso.
  let e : Cn.pt ≅ limit F := IsLimit.conePointUniqueUpToIso hCn (limit.isLimit F)
  have := hγ
  let c : ((presheafToSheaf J (Type w)).mapCone Cn).pt ≅ limit (F ⋙ presheafToSheaf J (Type w)) :=
    (Functor.mapIso (presheafToSheaf J (Type w)) e).trans (asIso γ)
  have hc_hom : c.hom = (presheafToSheaf J (Type w)).map e.hom ≫ γ := rfl
  have hcπ : ∀ k, ((presheafToSheaf J (Type w)).mapCone Cn).π.app k
      = c.hom ≫ limit.π (F ⋙ presheafToSheaf J (Type w)) k := by
    intro k
    have h1 : ((presheafToSheaf J (Type w)).mapCone Cn).π.app k
        = (presheafToSheaf J (Type w)).map (Cn.π.app k) := rfl
    rw [h1, hc_hom, Category.assoc, hγπ k, ← Functor.map_comp,
      limit.conePointUniqueUpToIso_hom_comp hCn]
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · intro S
    exact (limit.isLimit (F ⋙ presheafToSheaf J (Type w))).lift S ≫ c.inv
  · intro S k
    have h1 : c.inv ≫ ((presheafToSheaf J (Type w)).mapCone Cn).π.app k
        = limit.π (F ⋙ presheafToSheaf J (Type w)) k := by
      rw [hcπ k, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rw [Category.assoc, h1]
    exact (limit.isLimit (F ⋙ presheafToSheaf J (Type w))).fac S k
  · intro S m hm
    have huniq : m ≫ c.hom = (limit.isLimit (F ⋙ presheafToSheaf J (Type w))).lift S := by
      apply (limit.isLimit (F ⋙ presheafToSheaf J (Type w))).uniq
      intro k
      rw [Category.assoc]
      show m ≫ (c.hom ≫ limit.π (F ⋙ presheafToSheaf J (Type w)) k) = S.π.app k
      rw [← hcπ k]
      exact hm k
    calc m = (m ≫ c.hom) ≫ c.inv := by
          rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = (limit.isLimit (F ⋙ presheafToSheaf J (Type w))).lift S ≫ c.inv := by
          rw [huniq]

end HodgeAtoms.Stack
