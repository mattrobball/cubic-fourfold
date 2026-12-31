module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product

public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Naturality of the pointwise chosen pairs `(q, α)` for a section pair
whose projection pair square is cartesian on scheme fibres: the chosen
points and isomorphisms are respected by restriction along scheme
morphisms, by uniqueness after transport. -/
@[blueprint "section_pair_chosen_natural"]
theorem sectionPair_chosen_natural {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hX hY).obj (op U))
    (hpt : ∀ (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
        (τ : (sectionPairPresheaf f V hX hY).obj (op W)) (B : AlgebraicGeometry.Scheme.{u}ᵒᵖ)
        (x : W.V.obj.obj B),
      ∃! p : Σ q : U.V.obj.obj B,
          (W.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
            (U.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk q)),
        ∃ h1 : s.1.hom.app B p.1 = τ.1.hom.app B x,
          (V.v.app ⟨B⟩).toFunctor.map
              (eqToHom (congrArg
                (fun t : V.V.obj.obj B =>
                  (ULift.up (Discrete.mk t) :
                    (ofAlgSpace V.V).toSchPseudofunctor.obj ⟨B⟩)) h1)) ≫
            (τ.2.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk x)) =
          (s.2.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk p.1)) ≫
            (f.app ⟨B⟩).toFunctor.map p.2.inv)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (τ : (sectionPairPresheaf f V hX hY).obj (op W)) :
    (∀ {B B' : AlgebraicGeometry.Scheme.{u}ᵒᵖ} (u : B ⟶ B') (x : W.V.obj.obj B),
      U.V.obj.map u (Classical.choose (hpt W τ B x).exists).1 =
        (Classical.choose (hpt W τ B' (W.V.obj.map u x)).exists).1) ∧
    (∀ {B B' : AlgebraicGeometry.Scheme.{u}ᵒᵖ} (u : B ⟶ B') (x : W.V.obj.obj B),
      ∃ hq : (Classical.choose (hpt W τ B' (W.V.obj.map u x)).exists).1 =
          U.V.obj.map u (Classical.choose (hpt W τ B x).exists).1,
        (W.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
            (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map
              (Classical.choose (hpt W τ B x).exists).2.hom =
          (Classical.choose (hpt W τ B' (W.V.obj.map u x)).exists).2.hom ≫
            (U.v.app ⟨B'⟩).toFunctor.map
              (⟨hq⟩ : (ULift.up (Discrete.mk
                  (Classical.choose (hpt W τ B' (W.V.obj.map u x)).exists).1) :
                ULift.{u + 1} (Discrete (U.V.obj.obj B'))) ⟶
              (ULift.up (Discrete.mk
                  (U.V.obj.map u (Classical.choose (hpt W τ B x).exists).1)) :
                ULift.{u + 1} (Discrete (U.V.obj.obj B')))) ≫
            (U.v.naturality u.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk (Classical.choose (hpt W τ B x).exists).1))) := by
  classical
  have key : ∀ {B B' : AlgebraicGeometry.Scheme.{u}ᵒᵖ} (u : B ⟶ B') (x : W.V.obj.obj B),
      ∃ hq : (Classical.choose (hpt W τ B' (W.V.obj.map u x)).exists).1 =
          U.V.obj.map u (Classical.choose (hpt W τ B x).exists).1,
        (W.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
            (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map
              (Classical.choose (hpt W τ B x).exists).2.hom =
          (Classical.choose (hpt W τ B' (W.V.obj.map u x)).exists).2.hom ≫
            (U.v.app ⟨B'⟩).toFunctor.map
              (⟨hq⟩ : (ULift.up (Discrete.mk
                  (Classical.choose (hpt W τ B' (W.V.obj.map u x)).exists).1) :
                ULift.{u + 1} (Discrete (U.V.obj.obj B'))) ⟶
              (ULift.up (Discrete.mk
                  (U.V.obj.map u (Classical.choose (hpt W τ B x).exists).1)) :
                ULift.{u + 1} (Discrete (U.V.obj.obj B')))) ≫
            (U.v.naturality u.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk (Classical.choose (hpt W τ B x).exists).1)) := by
    intro B B' u x
    set x' := W.V.obj.map u x with hx'def
    set px := Classical.choose (hpt W τ B x).exists with hpxdef
    set pp := Classical.choose (hpt W τ B' x').exists with hppdef
    set q := px.1 with hqdef
    set qcomp := U.V.obj.map u q with hqcompdef
    set α := px.2 with hαdef
    set Yu := (Y.toSchPseudofunctor.map u.toLoc).toFunctor with hYudef
    set Xu := (X.toSchPseudofunctor.map u.toLoc).toFunctor with hXudef
    set cWh := (W.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) with hcWhdef
    set cWi := (W.v.naturality u.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk x)) with hcWidef
    set cUh := (U.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk q)) with hcUhdef
    set cUi := (U.v.naturality u.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk q)) with hcUidef
    obtain ⟨h1, h2⟩ := Classical.choose_spec (hpt W τ B x).exists
    rw [← hpxdef, ← hqdef] at h1
    have hcWhi : cWh ≫ cWi = 𝟙 _ := by
      have h := congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
        (W.v.naturality u.toLoc).hom_inv_id
      erw [Cat.Hom₂.comp_app] at h
      exact h
    have hcWih : cWi ≫ cWh = 𝟙 _ := by
      have h := congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
        (W.v.naturality u.toLoc).inv_hom_id
      erw [Cat.Hom₂.comp_app] at h
      exact h
    have hcUhi : cUh ≫ cUi = 𝟙 _ := by
      have h := congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk q)))
        (U.v.naturality u.toLoc).hom_inv_id
      erw [Cat.Hom₂.comp_app] at h
      exact h
    have hcUih : cUi ≫ cUh = 𝟙 _ := by
      have h := congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk q)))
        (U.v.naturality u.toLoc).inv_hom_id
      erw [Cat.Hom₂.comp_app] at h
      exact h
    let β : (W.v.app ⟨B'⟩).toFunctor.obj (ULift.up (Discrete.mk x')) ≅
        (U.v.app ⟨B'⟩).toFunctor.obj (ULift.up (Discrete.mk qcomp)) :=
      { hom := cWh ≫ Yu.map α.hom ≫ cUi
        inv := cUh ≫ Yu.map α.inv ≫ cWi
        hom_inv_id := by
          have hm : Yu.map α.hom ≫ Yu.map α.inv = 𝟙 _ := by
            rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
              CategoryTheory.Functor.map_id]
          calc (cWh ≫ Yu.map α.hom ≫ cUi) ≫ (cUh ≫ Yu.map α.inv ≫ cWi)
              = (cWh ≫ Yu.map α.hom) ≫ ((cUi ≫ cUh) ≫ (Yu.map α.inv ≫ cWi)) := by
                simp only [Category.assoc]
            _ = (cWh ≫ Yu.map α.hom) ≫ (Yu.map α.inv ≫ cWi) := by
                erw [hcUih, Category.id_comp]
            _ = cWh ≫ ((Yu.map α.hom ≫ Yu.map α.inv) ≫ cWi) := by
                simp only [Category.assoc]
            _ = cWh ≫ cWi := by erw [hm, Category.id_comp]
            _ = 𝟙 _ := hcWhi
        inv_hom_id := by
          have hm : Yu.map α.inv ≫ Yu.map α.hom = 𝟙 _ := by
            rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
              CategoryTheory.Functor.map_id]
          calc (cUh ≫ Yu.map α.inv ≫ cWi) ≫ (cWh ≫ Yu.map α.hom ≫ cUi)
              = (cUh ≫ Yu.map α.inv) ≫ ((cWi ≫ cWh) ≫ (Yu.map α.hom ≫ cUi)) := by
                simp only [Category.assoc]
            _ = (cUh ≫ Yu.map α.inv) ≫ (Yu.map α.hom ≫ cUi) := by
                erw [hcWih, Category.id_comp]
            _ = cUh ≫ ((Yu.map α.inv ≫ Yu.map α.hom) ≫ cUi) := by
                simp only [Category.assoc]
            _ = cUh ≫ cUi := by erw [hm, Category.id_comp]
            _ = 𝟙 _ := hcUhi }
    have hβhom' : β.hom = cWh ≫ Yu.map α.hom ≫ cUi := rfl
    have hβinv' : β.inv = cUh ≫ Yu.map α.inv ≫ cWi := rfl
    have h1' : s.1.hom.app B' qcomp = τ.1.hom.app B' x' := by
      rw [hqcompdef, hx'def]
      calc s.1.hom.app B' (U.V.obj.map u q)
          = V.V.obj.map u (s.1.hom.app B q) := NatTrans.naturality_apply s.1.hom u q
        _ = V.V.obj.map u (τ.1.hom.app B x) := congrArg _ h1
        _ = τ.1.hom.app B' (W.V.obj.map u x) :=
            (NatTrans.naturality_apply τ.1.hom u x).symm
    set τB := (τ.2.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk x)) with hτBdef
    set τB' := (τ.2.hom.as.app ⟨B'⟩).toNatTrans.app (ULift.up (Discrete.mk x')) with hτB'def
    set sB := (s.2.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk q)) with hsBdef
    set sB' := (s.2.hom.as.app ⟨B'⟩).toNatTrans.app (ULift.up (Discrete.mk qcomp)) with hsB'def
    set cVτ := (V.v.naturality u.toLoc).hom.toNatTrans.app
      (ULift.up (Discrete.mk (τ.1.hom.app B x))) with hcVτdef
    set cVs := (V.v.naturality u.toLoc).hom.toNatTrans.app
      (ULift.up (Discrete.mk (s.1.hom.app B q))) with hcVsdef
    set cFW := (f.naturality u.toLoc).hom.toNatTrans.app
      ((W.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk x))) with hcFWdef
    set cFU := (f.naturality u.toLoc).hom.toNatTrans.app
      ((U.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk q))) with hcFUdef
    set eB := eqToHom (congrArg
      (fun t : V.V.obj.obj B =>
        (ULift.up (Discrete.mk t) :
          (ofAlgSpace V.V).toSchPseudofunctor.obj ⟨B⟩)) h1) with heBdef
    set e' := eqToHom (congrArg
      (fun t : V.V.obj.obj B' =>
        (ULift.up (Discrete.mk t) :
          (ofAlgSpace V.V).toSchPseudofunctor.obj ⟨B'⟩)) h1') with he'def
    have h2' : (V.v.app ⟨B⟩).toFunctor.map eB ≫ τB =
        sB ≫ (f.app ⟨B⟩).toFunctor.map α.inv := h2
    set WFnat := ((Pseudofunctor.StrongTrans.vcomp W.v f).naturality u.toLoc).hom.toNatTrans.app
      (ULift.up (Discrete.mk x)) with hWFdef
    set UFnat := ((Pseudofunctor.StrongTrans.vcomp U.v f).naturality u.toLoc).hom.toNatTrans.app
      (ULift.up (Discrete.mk q)) with hUFdef
    set VTnat := ((Pseudofunctor.StrongTrans.vcomp
      (HodgeAtoms.Stack.ofPresheafHom τ.1.hom) V.v).naturality u.toLoc).hom.toNatTrans.app
      (ULift.up (Discrete.mk x)) with hVTdef
    set VSnat := ((Pseudofunctor.StrongTrans.vcomp
      (HodgeAtoms.Stack.ofPresheafHom s.1.hom) V.v).naturality u.toLoc).hom.toNatTrans.app
      (ULift.up (Discrete.mk q)) with hVSdef
    have hτnat : τB' ≫ WFnat = VTnat ≫ Xu.map τB :=
      congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
        (τ.2.hom.as.naturality u.toLoc)
    have hsnat : sB' ≫ UFnat = VSnat ≫ Xu.map sB :=
      congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk q)))
        (s.2.hom.as.naturality u.toLoc)
    have hWf : WFnat = (f.app ⟨B'⟩).toFunctor.map cWh ≫ cFW := by
      rw [hWFdef, hcWhdef, hcFWdef]
      erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
      erw [Category.id_comp, Category.id_comp, Category.comp_id]
      rfl
    have hUf : UFnat = (f.app ⟨B'⟩).toFunctor.map cUh ≫ cFU := by
      rw [hUFdef, hcUhdef, hcFUdef]
      erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
      erw [Category.id_comp, Category.id_comp, Category.comp_id]
      rfl
    have hVτ : VTnat = (V.v.app ⟨B'⟩).toFunctor.map
          (⟨NatTrans.naturality_apply τ.1.hom u x⟩ :
            (ULift.up (Discrete.mk (τ.1.hom.app B' x')) :
              ULift.{u + 1} (Discrete (V.V.obj.obj B'))) ⟶
            (ULift.up (Discrete.mk (V.V.obj.map u (τ.1.hom.app B x))) :
              ULift.{u + 1} (Discrete (V.V.obj.obj B')))) ≫ cVτ :=
      mapNatTrans_comp_naturality_app τ.1.hom V.v u x
    have hVs : VSnat = (V.v.app ⟨B'⟩).toFunctor.map
          (⟨NatTrans.naturality_apply s.1.hom u q⟩ :
            (ULift.up (Discrete.mk (s.1.hom.app B' qcomp)) :
              ULift.{u + 1} (Discrete (V.V.obj.obj B'))) ⟶
            (ULift.up (Discrete.mk (V.V.obj.map u (s.1.hom.app B q))) :
              ULift.{u + 1} (Discrete (V.V.obj.obj B')))) ≫ cVs :=
      mapNatTrans_comp_naturality_app s.1.hom V.v u q
    have hfα : (f.app ⟨B'⟩).toFunctor.map (Yu.map α.inv) ≫ cFW =
        cFU ≫ Xu.map ((f.app ⟨B⟩).toFunctor.map α.inv) :=
      (f.naturality u.toLoc).hom.toNatTrans.naturality α.inv
    set dEB : (ULift.up (Discrete.mk (V.V.obj.map u (s.1.hom.app B q))) :
          ULift.{u + 1} (Discrete (V.V.obj.obj B'))) ⟶
        (ULift.up (Discrete.mk (V.V.obj.map u (τ.1.hom.app B x))) :
          ULift.{u + 1} (Discrete (V.V.obj.obj B'))) :=
      ((ofAlgSpace V.V).toSchPseudofunctor.map u.toLoc).toFunctor.map eB with hdEBdef
    have hcVnat : (V.v.app ⟨B'⟩).toFunctor.map dEB ≫ cVτ =
        cVs ≫ Xu.map ((V.v.app ⟨B⟩).toFunctor.map eB) :=
      (V.v.naturality u.toLoc).hom.toNatTrans.naturality eB
    have he' : e' = (⟨h1'⟩ :
          (ULift.up (Discrete.mk (s.1.hom.app B' qcomp)) :
            ULift.{u + 1} (Discrete (V.V.obj.obj B'))) ⟶
          (ULift.up (Discrete.mk (τ.1.hom.app B' x')) :
            ULift.{u + 1} (Discrete (V.V.obj.obj B')))) :=
      Subsingleton.elim _ _
    have hdisc : (⟨h1'⟩ :
          (ULift.up (Discrete.mk (s.1.hom.app B' qcomp)) :
            ULift.{u + 1} (Discrete (V.V.obj.obj B'))) ⟶
          (ULift.up (Discrete.mk (τ.1.hom.app B' x')) :
            ULift.{u + 1} (Discrete (V.V.obj.obj B')))) ≫
          (⟨NatTrans.naturality_apply τ.1.hom u x⟩ :
            (ULift.up (Discrete.mk (τ.1.hom.app B' x')) :
              ULift.{u + 1} (Discrete (V.V.obj.obj B'))) ⟶
            (ULift.up (Discrete.mk (V.V.obj.map u (τ.1.hom.app B x))) :
              ULift.{u + 1} (Discrete (V.V.obj.obj B')))) =
        (⟨NatTrans.naturality_apply s.1.hom u q⟩ :
          (ULift.up (Discrete.mk (s.1.hom.app B' qcomp)) :
            ULift.{u + 1} (Discrete (V.V.obj.obj B'))) ⟶
          (ULift.up (Discrete.mk (V.V.obj.map u (s.1.hom.app B q))) :
            ULift.{u + 1} (Discrete (V.V.obj.obj B')))) ≫ dEB :=
      Subsingleton.elim _ _
    have hcomp2 : (V.v.app ⟨B'⟩).toFunctor.map e' ≫ τB' =
        sB' ≫ (f.app ⟨B'⟩).toFunctor.map β.inv := by
      have hfβinv : (f.app ⟨B'⟩).toFunctor.map β.inv =
          (f.app ⟨B'⟩).toFunctor.map cUh ≫
            ((f.app ⟨B'⟩).toFunctor.map (Yu.map α.inv) ≫
              (f.app ⟨B'⟩).toFunctor.map cWi) := by
        erw [hβinv', CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]; rfl
      have hWFi : WFnat ≫ ((Pseudofunctor.StrongTrans.vcomp W.v f).naturality u.toLoc).inv.toNatTrans.app
                (ULift.up (Discrete.mk x)) = 𝟙 _ := by
        have h := congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
          ((Pseudofunctor.StrongTrans.vcomp W.v f).naturality u.toLoc).hom_inv_id
        erw [Cat.Hom₂.comp_app] at h
        exact h
      have hpost : (sB' ≫ (f.app ⟨B'⟩).toFunctor.map β.inv) ≫ WFnat =
          ((V.v.app ⟨B'⟩).toFunctor.map e' ≫ τB') ≫ WFnat := by
        erw [Category.assoc sB' ((f.app ⟨B'⟩).toFunctor.map β.inv) WFnat]
        erw [hfβinv]
        nth_rewrite 1 [hWf]
        erw [Category.assoc ((f.app ⟨B'⟩).toFunctor.map cUh) (((f.app ⟨B'⟩).toFunctor.map (Yu.map α.inv) ≫ (f.app ⟨B'⟩).toFunctor.map cWi))
          ((f.app ⟨B'⟩).toFunctor.map cWh ≫ cFW)]
        erw [Category.assoc ((f.app ⟨B'⟩).toFunctor.map (Yu.map α.inv)) ((f.app ⟨B'⟩).toFunctor.map cWi) ((f.app ⟨B'⟩).toFunctor.map cWh ≫ cFW)]
        erw [← Category.assoc ((f.app ⟨B'⟩).toFunctor.map cWi) ((f.app ⟨B'⟩).toFunctor.map cWh) cFW]
        erw [← CategoryTheory.Functor.map_comp (f.app ⟨B'⟩).toFunctor cWi cWh, hcWih,
          CategoryTheory.Functor.map_id, Category.id_comp]
        erw [hfα]
        erw [← Category.assoc ((f.app ⟨B'⟩).toFunctor.map cUh) cFU (Xu.map ((f.app ⟨B⟩).toFunctor.map α.inv))]
        erw [← hUf]
        erw [← Category.assoc sB' UFnat (Xu.map ((f.app ⟨B⟩).toFunctor.map α.inv))]
        erw [hsnat]
        erw [Category.assoc VSnat (Xu.map sB) (Xu.map ((f.app ⟨B⟩).toFunctor.map α.inv))]
        erw [← CategoryTheory.Functor.map_comp Xu sB ((f.app ⟨B⟩).toFunctor.map α.inv)]
        erw [← h2']
        erw [CategoryTheory.Functor.map_comp Xu ((V.v.app ⟨B⟩).toFunctor.map eB) τB]
        erw [hVs]
        erw [Category.assoc ((V.v.app ⟨B'⟩).toFunctor.map (⟨NatTrans.naturality_apply s.1.hom u q⟩ :
            (ULift.up (Discrete.mk (s.1.hom.app B' qcomp)) :
              ULift.{u + 1} (Discrete (V.V.obj.obj B'))) ⟶
            (ULift.up (Discrete.mk (V.V.obj.map u (s.1.hom.app B q))) :
              ULift.{u + 1} (Discrete (V.V.obj.obj B'))))) cVs
          (Xu.map ((V.v.app ⟨B⟩).toFunctor.map eB) ≫ Xu.map τB)]
        erw [← Category.assoc cVs (Xu.map ((V.v.app ⟨B⟩).toFunctor.map eB)) (Xu.map τB)]
        erw [← hcVnat]
        erw [Category.assoc ((V.v.app ⟨B'⟩).toFunctor.map dEB) cVτ (Xu.map τB)]
        erw [← Category.assoc ((V.v.app ⟨B'⟩).toFunctor.map (⟨NatTrans.naturality_apply s.1.hom u q⟩ :
            (ULift.up (Discrete.mk (s.1.hom.app B' qcomp)) :
              ULift.{u + 1} (Discrete (V.V.obj.obj B'))) ⟶
            (ULift.up (Discrete.mk (V.V.obj.map u (s.1.hom.app B q))) :
              ULift.{u + 1} (Discrete (V.V.obj.obj B')))))
          ((V.v.app ⟨B'⟩).toFunctor.map dEB) (cVτ ≫ Xu.map τB)]
        erw [← CategoryTheory.Functor.map_comp (V.v.app ⟨B'⟩).toFunctor (⟨NatTrans.naturality_apply s.1.hom u q⟩ :
            (ULift.up (Discrete.mk (s.1.hom.app B' qcomp)) :
              ULift.{u + 1} (Discrete (V.V.obj.obj B'))) ⟶
            (ULift.up (Discrete.mk (V.V.obj.map u (s.1.hom.app B q))) :
              ULift.{u + 1} (Discrete (V.V.obj.obj B')))) dEB]
        erw [← hdisc]
        erw [← he']
        erw [CategoryTheory.Functor.map_comp (V.v.app ⟨B'⟩).toFunctor e' (⟨NatTrans.naturality_apply τ.1.hom u x⟩ :
            (ULift.up (Discrete.mk (τ.1.hom.app B' x')) :
              ULift.{u + 1} (Discrete (V.V.obj.obj B'))) ⟶
            (ULift.up (Discrete.mk (V.V.obj.map u (τ.1.hom.app B x))) :
              ULift.{u + 1} (Discrete (V.V.obj.obj B'))))]
        erw [Category.assoc ((V.v.app ⟨B'⟩).toFunctor.map e')
          ((V.v.app ⟨B'⟩).toFunctor.map (⟨NatTrans.naturality_apply τ.1.hom u x⟩ :
            (ULift.up (Discrete.mk (τ.1.hom.app B' x')) :
              ULift.{u + 1} (Discrete (V.V.obj.obj B'))) ⟶
            (ULift.up (Discrete.mk (V.V.obj.map u (τ.1.hom.app B x))) :
              ULift.{u + 1} (Discrete (V.V.obj.obj B')))))
          (cVτ ≫ Xu.map τB)]
        erw [← Category.assoc ((V.v.app ⟨B'⟩).toFunctor.map (⟨NatTrans.naturality_apply τ.1.hom u x⟩ :
            (ULift.up (Discrete.mk (τ.1.hom.app B' x')) :
              ULift.{u + 1} (Discrete (V.V.obj.obj B'))) ⟶
            (ULift.up (Discrete.mk (V.V.obj.map u (τ.1.hom.app B x))) :
              ULift.{u + 1} (Discrete (V.V.obj.obj B'))))) cVτ (Xu.map τB)]
        erw [← hVτ]
        erw [← hτnat]
        erw [← Category.assoc ((V.v.app ⟨B'⟩).toFunctor.map e') τB' WFnat]
      have hpost' := congrArg (· ≫ ((Pseudofunctor.StrongTrans.vcomp W.v f).naturality u.toLoc).inv.toNatTrans.app
          (ULift.up (Discrete.mk x))) hpost.symm
      erw [Category.assoc ((V.v.app ⟨B'⟩).toFunctor.map e' ≫ τB') WFnat (((Pseudofunctor.StrongTrans.vcomp W.v f).naturality u.toLoc).inv.toNatTrans.app
          (ULift.up (Discrete.mk x))),
        hWFi, Category.comp_id] at hpost'
      erw [Category.assoc (sB' ≫ (f.app ⟨B'⟩).toFunctor.map β.inv) WFnat (((Pseudofunctor.StrongTrans.vcomp W.v f).naturality u.toLoc).inv.toNatTrans.app
          (ULift.up (Discrete.mk x))),
        hWFi, Category.comp_id] at hpost'
      exact hpost'
    have hcomp : ∃ h1'' : s.1.hom.app B'
          (⟨qcomp, β⟩ : Σ q : U.V.obj.obj B',
            (W.v.app ⟨B'⟩).toFunctor.obj (ULift.up (Discrete.mk x')) ≅
              (U.v.app ⟨B'⟩).toFunctor.obj (ULift.up (Discrete.mk q))).1 =
          τ.1.hom.app B' x',
        (V.v.app ⟨B'⟩).toFunctor.map
            (eqToHom (congrArg
              (fun t : V.V.obj.obj B' =>
                (ULift.up (Discrete.mk t) :
                  (ofAlgSpace V.V).toSchPseudofunctor.obj ⟨B'⟩)) h1'')) ≫
          (τ.2.hom.as.app ⟨B'⟩).toNatTrans.app (ULift.up (Discrete.mk x')) =
        (s.2.hom.as.app ⟨B'⟩).toNatTrans.app
            (ULift.up (Discrete.mk
              (⟨qcomp, β⟩ : Σ q : U.V.obj.obj B',
                (W.v.app ⟨B'⟩).toFunctor.obj (ULift.up (Discrete.mk x')) ≅
                  (U.v.app ⟨B'⟩).toFunctor.obj (ULift.up (Discrete.mk q))).1)) ≫
          (f.app ⟨B'⟩).toFunctor.map
            (⟨qcomp, β⟩ : Σ q : U.V.obj.obj B',
              (W.v.app ⟨B'⟩).toFunctor.obj (ULift.up (Discrete.mk x')) ≅
                (U.v.app ⟨B'⟩).toFunctor.obj (ULift.up (Discrete.mk q))).2.inv :=
      ⟨h1', hcomp2⟩
    have hpp : ∃ h1'' : s.1.hom.app B' pp.1 = τ.1.hom.app B' x',
        (V.v.app ⟨B'⟩).toFunctor.map
            (eqToHom (congrArg
              (fun t : V.V.obj.obj B' =>
                (ULift.up (Discrete.mk t) :
                  (ofAlgSpace V.V).toSchPseudofunctor.obj ⟨B'⟩)) h1'')) ≫
          (τ.2.hom.as.app ⟨B'⟩).toNatTrans.app (ULift.up (Discrete.mk x')) =
        (s.2.hom.as.app ⟨B'⟩).toNatTrans.app (ULift.up (Discrete.mk pp.1)) ≫
          (f.app ⟨B'⟩).toFunctor.map pp.2.inv := by
      have h := Classical.choose_spec (hpt W τ B' x').exists
      rwa [← hppdef] at h
    have huniq : (⟨qcomp, β⟩ : Σ q : U.V.obj.obj B',
          (W.v.app ⟨B'⟩).toFunctor.obj (ULift.up (Discrete.mk x')) ≅
            (U.v.app ⟨B'⟩).toFunctor.obj (ULift.up (Discrete.mk q))) = pp :=
      (hpt W τ B' x').unique hcomp hpp
    have hq : pp.1 = qcomp := (congrArg Sigma.fst huniq).symm
    refine ⟨hq, ?_⟩
    have hβhom : β.hom = pp.2.hom ≫ (U.v.app ⟨B'⟩).toFunctor.map
        (⟨hq⟩ : (ULift.up (Discrete.mk pp.1) :
          ULift.{u + 1} (Discrete (U.V.obj.obj B'))) ⟶
        (ULift.up (Discrete.mk qcomp) :
          ULift.{u + 1} (Discrete (U.V.obj.obj B')))) := by
      have hβheq : β ≍ pp.2 := (Sigma.ext_iff.1 huniq).2
      have htrans : ∀ {P Q : (Y.toSchPseudofunctor.obj ⟨B'⟩)} (e : P = Q)
          (i : (W.v.app ⟨B'⟩).toFunctor.obj (ULift.up (Discrete.mk x')) ≅ P),
          (i ≪≫ eqToIso e) ≍ i := by
        intro P Q e i
        subst e
        simp
      set βt := β ≪≫ eqToIso (congrArg (fun t : U.V.obj.obj B' =>
        (U.v.app ⟨B'⟩).toFunctor.obj (ULift.up (Discrete.mk t))) hq.symm) with hβtdef
      have hβt_eq : βt = pp.2 :=
        eq_of_heq ((htrans _ β).trans hβheq)
      have hstar : β.hom ≫ eqToHom (congrArg (fun t : U.V.obj.obj B' =>
            (U.v.app ⟨B'⟩).toFunctor.obj (ULift.up (Discrete.mk t))) hq.symm) = pp.2.hom :=
        congrArg Iso.hom hβt_eq
      have hcomp_id_gen : ∀ (a b : U.V.obj.obj B') (h : a = b),
          eqToHom (congrArg (fun t : U.V.obj.obj B' =>
              (U.v.app ⟨B'⟩).toFunctor.obj (ULift.up (Discrete.mk t))) h) ≫
            (U.v.app ⟨B'⟩).toFunctor.map (⟨h.symm⟩ :
              (ULift.up (Discrete.mk b) :
                ULift.{u + 1} (Discrete (U.V.obj.obj B'))) ⟶
              (ULift.up (Discrete.mk a) :
                ULift.{u + 1} (Discrete (U.V.obj.obj B')))) = 𝟙 _ := by
        intro a b h
        subst h
        erw [eqToHom_refl, Category.id_comp]
        exact CategoryTheory.Functor.map_id _ _
      have hcomp_id : eqToHom (congrArg (fun t : U.V.obj.obj B' =>
            (U.v.app ⟨B'⟩).toFunctor.obj (ULift.up (Discrete.mk t))) hq.symm) ≫
            (U.v.app ⟨B'⟩).toFunctor.map (⟨hq⟩ : (ULift.up (Discrete.mk pp.1) :
          ULift.{u + 1} (Discrete (U.V.obj.obj B'))) ⟶
        (ULift.up (Discrete.mk qcomp) :
          ULift.{u + 1} (Discrete (U.V.obj.obj B')))) = 𝟙 _ :=
        hcomp_id_gen qcomp pp.1 hq.symm
      erw [← hstar]
      erw [Category.assoc β.hom (eqToHom (congrArg (fun t : U.V.obj.obj B' =>
            (U.v.app ⟨B'⟩).toFunctor.obj (ULift.up (Discrete.mk t))) hq.symm)) ((U.v.app ⟨B'⟩).toFunctor.map (⟨hq⟩ : (ULift.up (Discrete.mk pp.1) :
          ULift.{u + 1} (Discrete (U.V.obj.obj B'))) ⟶
        (ULift.up (Discrete.mk qcomp) :
          ULift.{u + 1} (Discrete (U.V.obj.obj B'))))),
        hcomp_id, Category.comp_id]
    rw [hβhom'] at hβhom
    have step1 : cWh ≫ Yu.map α.hom = (cWh ≫ Yu.map α.hom ≫ cUi) ≫ cUh := by
      erw [← Category.assoc cWh (Yu.map α.hom) cUi,
        Category.assoc (cWh ≫ Yu.map α.hom) cUi cUh, hcUih, Category.comp_id]
    have step2 : (cWh ≫ Yu.map α.hom ≫ cUi) ≫ cUh =
        pp.2.hom ≫ (U.v.app ⟨B'⟩).toFunctor.map
          (⟨hq⟩ : (ULift.up (Discrete.mk pp.1) :
            ULift.{u + 1} (Discrete (U.V.obj.obj B'))) ⟶
          (ULift.up (Discrete.mk qcomp) :
            ULift.{u + 1} (Discrete (U.V.obj.obj B')))) ≫ cUh := by
      rw [← Category.assoc pp.2.hom ((U.v.app ⟨B'⟩).toFunctor.map
        (⟨hq⟩ : (ULift.up (Discrete.mk pp.1) :
          ULift.{u + 1} (Discrete (U.V.obj.obj B'))) ⟶
        (ULift.up (Discrete.mk qcomp) :
          ULift.{u + 1} (Discrete (U.V.obj.obj B'))))) cUh]
      exact congrArg (· ≫ cUh) hβhom
    exact step1.trans step2
  constructor
  · intro B B' u x
    obtain ⟨hq, -⟩ := key u x
    exact hq.symm
  · intro B B' u x
    exact key u x

end HodgeAtoms.Stack
