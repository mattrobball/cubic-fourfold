module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.api
public import Mathlib.CategoryTheory.Endomorphism
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.split_torus_power_isogeny
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.isogeny_stage.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.global_labels.api

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.HomotopyFixedFiber
universe u v w z r u' v'

/-- Moving a label along an equality of test objects. -/
theorem eqToHom_label_transport {C : Type u} [Category.{v} C] (G : Cᵒᵖ ⥤ GrpCat.{r})
    {d d' : Cᵒᵖ} (h : d = d') {a : Grothendieck (deloopedPresheaf G)}
    (h₁ : a = G.singleObjSection.toFunctor.obj d) (h₂ : a = G.singleObjSection.toFunctor.obj d')
    (t : G.obj d) (t' : G.obj d') (ht : G.map (eqToHom h) t = t') :
    eqToHom h₁ ≫ Stack.singleObjSectionLabel (P := G) d t ≫ eqToHom h₁.symm =
      eqToHom h₂ ≫ Stack.singleObjSectionLabel (P := G) d' t' ≫ eqToHom h₂.symm := by
  subst h
  rw [eqToHom_refl, G.map_id] at ht
  subst ht
  rfl

/-- A homomorphism of group presheaves carries the identity section to the identity section. -/
theorem singleObjSection_comp_map {C : Type u} [Category.{v} C] {G H : Cᵒᵖ ⥤ GrpCat.{r}}
    (ρ : H ⟶ G) : H.singleObjSection.toFunctor ⋙
      Grothendieck.map (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat)) =
        G.singleObjSection.toFunctor := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro a b f
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine Grothendieck.ext _ _ rfl ?_
  refine (Category.id_comp _).trans ?_
  refine (G.singleObjFiber_def _).symm.trans (Eq.trans ?_ (G.singleObjFiber_def _))
  refine (Functor.singleObjFiber_map_whiskerRight (F := H) (𝟭 _) ρ _).trans ?_
  have h₁ : H.singleObjFiber (H.singleObjSection.toFunctor.map f) = 1 :=
    (H.singleObjFiber_def _).trans (H.singleObjSection_map f)
  have h₂ : G.singleObjFiber (G.singleObjSection.toFunctor.map f) = 1 :=
    (G.singleObjFiber_def _).trans (G.singleObjSection_map f)
  exact (congrArg (fun g => ρ.app b g) h₁).trans ((map_one (ρ.app b).hom).trans h₂.symm)

/-- A homomorphism of group presheaves acts on labels. -/
theorem map_singleObjSectionLabel {C : Type u} [Category.{v} C] {G H : Cᵒᵖ ⥤ GrpCat.{r}}
    (ρ : H ⟶ G) (d : Cᵒᵖ) (t : H.obj d) :
    (Grothendieck.map (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).map
        (Stack.singleObjSectionLabel (P := H) d t) =
      Stack.singleObjSectionLabel (P := G) d (ρ.app d t) := by
  refine Grothendieck.ext _ _ rfl ?_
  refine (Category.id_comp _).trans ?_
  refine (G.singleObjFiber_def _).symm.trans (Eq.trans ?_ (G.singleObjFiber_def _))
  refine (Functor.singleObjFiber_map_whiskerRight (F := H) (𝟭 _) ρ _).trans ?_
  exact (congrArg (fun g => ρ.app d g) (H.singleObjFiber_def _)).trans
    (G.singleObjFiber_def (Stack.singleObjSectionLabel (P := G) d (ρ.app d t))).symm

/-- Endomorphisms that agree up to transport still agree after a functor. -/
theorem eqToHom_conj_map {E E' : Type*} [Category* E] [Category* E'] (M : E ⥤ E') {x y : E}
    (h : x = y) (l : y ⟶ y) (k : x ⟶ x) (hk : k = eqToHom h ≫ l ≫ eqToHom h.symm) {z : E'}
    (e₁ : z = M.obj x) (e₂ : z = M.obj y) (m : z ⟶ z)
    (hm : m = eqToHom e₁ ≫ M.map k ≫ eqToHom e₁.symm) :
    m = eqToHom e₂ ≫ M.map l ≫ eqToHom e₂.symm := by
  subst h
  rw [hk, eqToHom_refl, Category.id_comp, Category.comp_id] at hm
  exact hm

/-- Labelled automorphisms of a family are carried along a functor over a homomorphism of
label groups, and read over a slice. -/
theorem exists_slice_labelled_aut
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {G H : Cᵒᵖ ⥤ GrpCat.{r}}
    (ρ : H ⟶ G) (x : C) (J : D ⥤ C) (N : Over x ⥤ D) (hN : N ⋙ J = Over.forget x)
    {L L' : Type*} [Category* L] [Category* L'] (Q : L ⥤ Grothendieck (deloopedPresheaf H))
    (P : L' ⥤ Grothendieck (deloopedPresheaf G)) (q : L ⥤ L')
    (hq : q ⋙ P = Q ⋙ Grothendieck.map
      (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat)))
    (Z : Dᵒᵖ ⥤ L) (hZ : Z ⋙ Q = J.op ⋙ H.singleObjSection.toFunctor)
    (π : H ⟶ H) (σ : ∀ W : D, H.obj (op (J.obj W)) →* Aut (Z.obj (op W)))
    (hσ : ∀ {W V : D} (f : V ⟶ W) (g : H.obj (op (J.obj W))),
      (σ W g).asIso.hom ≫ Z.map f.op =
        Z.map f.op ≫ (σ V (H.map (J.map f).op g)).asIso.hom)
    (hlabel : ∀ (W : D) (g : H.obj (op (J.obj W))),
      Q.map (σ W g).asIso.hom = eqToHom (Functor.congr_obj hZ (op W)) ≫
        Stack.singleObjSectionLabel (P := H) (op (J.obj W)) (π.app _ g) ≫
        eqToHom (Functor.congr_obj hZ (op W)).symm) :
    ∃ (hB : (N.op ⋙ Z ⋙ q) ⋙ P = (Over.forget x).op ⋙ G.singleObjSection.toFunctor)
      (σ' : ∀ d : (Over x)ᵒᵖ, H.obj ((Over.forget x).op.obj d) →* Aut ((N.op ⋙ Z ⋙ q).obj d)),
      (∀ {d e : (Over x)ᵒᵖ} (f : d ⟶ e) (g : H.obj ((Over.forget x).op.obj d)),
        (σ' d g).asIso.hom ≫ (N.op ⋙ Z ⋙ q).map f =
          (N.op ⋙ Z ⋙ q).map f ≫ (σ' e (H.map ((Over.forget x).op.map f) g)).asIso.hom) ∧
      ∀ (d : (Over x)ᵒᵖ) (g : H.obj ((Over.forget x).op.obj d)),
        P.map (σ' d g).asIso.hom = eqToHom (Functor.congr_obj hB d) ≫
          Stack.singleObjSectionLabel (P := G) ((Over.forget x).op.obj d) ((π ≫ ρ).app _ g) ≫
          eqToHom (Functor.congr_obj hB d).symm := by
  let M := Grothendieck.map (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))
  have hB : (N.op ⋙ Z ⋙ q) ⋙ P = (Over.forget x).op ⋙ G.singleObjSection.toFunctor := by
    have h₁ : N.op ⋙ J.op = (Over.forget x).op := congrArg Functor.op hN
    calc (N.op ⋙ Z ⋙ q) ⋙ P = (N.op ⋙ Z) ⋙ q ⋙ P := rfl
      _ = (N.op ⋙ Z) ⋙ Q ⋙ M := congrArg (fun K => (N.op ⋙ Z) ⋙ K) hq
      _ = N.op ⋙ (Z ⋙ Q) ⋙ M := rfl
      _ = N.op ⋙ (J.op ⋙ H.singleObjSection.toFunctor) ⋙ M := congrArg (fun K => N.op ⋙ K ⋙ M) hZ
      _ = (N.op ⋙ J.op) ⋙ H.singleObjSection.toFunctor ⋙ M := rfl
      _ = _ := congrArg₂ (fun K L => K ⋙ L) h₁ (singleObjSection_comp_map ρ)
  have hd (d : (Over x)ᵒᵖ) : (Over.forget x).op.obj d = op (J.obj (N.obj d.unop)) :=
    congrArg op (Functor.congr_obj hN d.unop).symm
  let σ' (d : (Over x)ᵒᵖ) : H.obj ((Over.forget x).op.obj d) →* Aut ((N.op ⋙ Z ⋙ q).obj d) :=
    ((Functor.mapAut (Z.obj (op (N.obj d.unop))) q).comp (σ (N.obj d.unop))).comp
      (H.map (eqToHom (hd d))).hom
  refine ⟨hB, σ', ?_, ?_⟩
  · intro d e f g
    have h := congrArg (fun m => q.map m) (hσ (N.map f.unop) (H.map (eqToHom (hd d)) g))
    refine (q.map_comp _ _).symm.trans (h.trans ((q.map_comp _ _).trans ?_))
    refine congrArg (fun t => q.map (Z.map (N.map f.unop).op) ≫
      q.map (σ (N.obj e.unop) t).asIso.hom) ?_
    have hf := Functor.congr_hom hN f.unop
    have hc : eqToHom (hd d) ≫ (J.map (N.map f.unop)).op =
        (Over.forget x).op.map f ≫ eqToHom (hd e) := by
      apply Quiver.Hom.unop_inj
      simp only [unop_comp, eqToHom_unop, Quiver.Hom.unop_op]
      refine (congrArg (· ≫ eqToHom _) hf).trans ?_
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rfl
    have hm := (H.map_comp _ _).symm.trans ((congrArg H.map hc).trans (H.map_comp _ _))
    exact ConcreteCategory.congr_hom hm g
  · intro d g
    have hM := map_singleObjSectionLabel ρ (op (J.obj (N.obj d.unop)))
      (π.app _ (H.map (eqToHom (hd d)) g))
    have ht : G.map (eqToHom (hd d).symm)
        (ρ.app _ (π.app _ (H.map (eqToHom (hd d)) g))) = (π ≫ ρ).app _ g := by
      have hn := ConcreteCategory.congr_hom ((π ≫ ρ).naturality (eqToHom (hd d))) g
      refine (congrArg (G.map (eqToHom (hd d).symm)) hn).trans ?_
      have hi : G.map (eqToHom (hd d)) ≫ G.map (eqToHom (hd d).symm) = 𝟙 _ := by
        rw [← G.map_comp, eqToHom_trans, eqToHom_refl, G.map_id]
      exact ConcreteCategory.congr_hom hi _
    refine Eq.trans ?_ (eqToHom_label_transport G (hd d).symm
      ((Functor.congr_obj hB d).trans (congrArg G.singleObjSection.toFunctor.obj (hd d)))
      (Functor.congr_obj hB d) _ _ ht)
    have e₁ : P.obj ((N.op ⋙ Z ⋙ q).obj d) = M.obj (Q.obj (Z.obj (op (N.obj d.unop)))) :=
      Functor.congr_obj hq _
    have e₂ : P.obj ((N.op ⋙ Z ⋙ q).obj d) =
        M.obj (H.singleObjSection.toFunctor.obj (op (J.obj (N.obj d.unop)))) :=
      (Functor.congr_obj hB d).trans (congrArg G.singleObjSection.toFunctor.obj (hd d))
    exact (eqToHom_conj_map M (Functor.congr_obj hZ (op (N.obj d.unop))) _ _
      (hlabel (N.obj d.unop) (H.map (eqToHom (hd d)) g)) e₁ e₂ _
      (Functor.congr_hom hq (σ (N.obj d.unop) (H.map (eqToHom (hd d)) g)).asIso.hom)).trans
      (congrArg (fun l => eqToHom e₂ ≫ l ≫ eqToHom e₂.symm) hM)

/-- Labelled automorphisms of a family for a restricted action, read over a slice, give an
object fixed for the composed homomorphism with the given value. -/
theorem exists_evaluate_of_family_aut
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {G H : Cᵒᵖ ⥤ GrpCat.{r}}
    (ρ : H ⟶ G) {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F)
    (x : C) (J : D ⥤ C) (N : Over x ⥤ D) (hN : N ⋙ J = Over.forget x)
    (Z : Dᵒᵖ ⥤ (A.restrictGroup ρ).action.Grothendieck)
    (hZ : Z ⋙ Pseudofunctor.Grothendieck.forget (A.restrictGroup ρ).action =
      J.op ⋙ H.singleObjSection.toFunctor)
    (π : H ⟶ H) (σ : ∀ W : D, H.obj (op (J.obj W)) →* Aut (Z.obj (op W)))
    (hσ : ∀ {W V : D} (f : V ⟶ W) (g : H.obj (op (J.obj W))),
      (σ W g).asIso.hom ≫ Z.map f.op =
        Z.map f.op ≫ (σ V (H.map (J.map f).op g)).asIso.hom)
    (hlabel : ∀ (W : D) (g : H.obj (op (J.obj W))),
      (σ W g).asIso.hom.base = eqToHom (Functor.congr_obj hZ (op W)) ≫
        Stack.singleObjSectionLabel (P := H) (op (J.obj W)) (π.app _ g) ≫
        eqToHom (Functor.congr_obj hZ (op W)).symm) :
    ∃ y : HomotopyFixedFiber (π ≫ ρ) A x,
      (evaluate (π ≫ ρ) A x).obj y =
        (Stack.grothendieckPrecomp (Grothendieck.map (Functor.whiskerRight ρ
          (forget₂ GrpCat MonCat ⋙ MonCat.toCat))) A.action).obj
            (Z.obj (op (N.obj (Over.mk (𝟙 x))))) := by
  let q : (A.restrictGroup ρ).action.Grothendieck ⥤ A.action.Grothendieck :=
    Stack.grothendieckPrecomp (Grothendieck.map (Functor.whiskerRight ρ
      (forget₂ GrpCat MonCat ⋙ MonCat.toCat))) A.action
  obtain ⟨hB, σ', h₁, h₂⟩ := exists_slice_labelled_aut ρ x J N hN
    (Pseudofunctor.Grothendieck.forget (A.restrictGroup ρ).action)
    (Pseudofunctor.Grothendieck.forget A.action) q rfl Z hZ π σ hσ hlabel
  exact exists_evaluate_of_labelled_aut (π ≫ ρ) A x (N.op ⋙ Z ⋙ q) hB σ' h₁ h₂

/-- A family of labelled objects for a torus acting through an isogeny whose objects admit
automorphisms lifting a positive power of every label has a value fixed by a torus stage. -/
theorem exists_fixed_object_of_labelled_power {S : Scheme.{u}} {T T' : Grp (Over S)}
    (hT' : IsSplitTorusOver T') (ρ : T' ⟶ T) (hρ : TauCeti.GroupScheme.IsIsogeny ρ)
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) F) {U : Scheme.{u}} (b : U ⟶ S)
    (Z : (Over U)ᵒᵖ ⥤ (A.restrictGroup (yonedaGrp.map ρ)).action.Grothendieck)
    (hZ : Z ⋙ Pseudofunctor.Grothendieck.forget (A.restrictGroup (yonedaGrp.map ρ)).action =
      (Over.map b).op ⋙ (yonedaGrp.obj T').singleObjSection.toFunctor)
    (n : ℕ) (hn : 0 < n)
    (σ : ∀ W : Over U, (yonedaGrp.obj T').obj (op ((Over.map b).obj W)) →* Aut (Z.obj (op W)))
    (hσ : ∀ {W V : Over U} (f : V ⟶ W) (g : (yonedaGrp.obj T').obj (op ((Over.map b).obj W))),
      (σ W g).asIso.hom ≫ Z.map f.op =
        Z.map f.op ≫ (σ V ((yonedaGrp.obj T').map ((Over.map b).map f).op g)).asIso.hom)
    (hlabel : ∀ (W : Over U) (g : (yonedaGrp.obj T').obj (op ((Over.map b).obj W))),
      (σ W g).asIso.hom.base = eqToHom (Functor.congr_obj hZ (op W)) ≫
        Stack.singleObjSectionLabel (P := yonedaGrp.obj T') (op ((Over.map b).obj W)) (g ^ n) ≫
        eqToHom (Functor.congr_obj hZ (op W)).symm) :
    ∃ (i : TorusReparametrizations T) (y : HomotopyFixedFiber i.overTarget A (Over.mk b)),
      (HomotopyFixedFiber.evaluate i.overTarget A (Over.mk b)).obj y =
        (Stack.grothendieckPrecomp (Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
          (forget₂ GrpCat MonCat ⋙ MonCat.toCat))) A.action).obj (Z.obj (op (Over.mk (𝟙 U)))) := by
  have := hT'.isCommMonObj
  let m : LocallyConstant S ℕ := LocallyConstant.const S n
  let p := locallyConstantPow T' m
  have hi := (hT'.isIsogeny_locallyConstantPow m fun _ => hn).comp hρ
  have hN : Over.iteratedSliceForward (Over.mk b) ⋙ Over.map b = Over.forget (Over.mk b) := by
    have hl {P Q : Over S} (h : P = Q) : (eqToHom h).left = eqToHom (congrArg (·.left) h) := by
      subst h; rfl
    refine CategoryTheory.Functor.ext (fun g => congrArg Over.mk (Over.w g.hom)) ?_
    intro g h f
    apply Over.OverMorphism.ext
    refine Eq.trans ?_ (congrArg₂ (fun u v => u ≫ f.left.left ≫ v) (hl _) (hl _)).symm
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  have key : ∃ y : HomotopyFixedFiber (yonedaGrp.map (p ≫ ρ)) A (Over.mk b),
      (HomotopyFixedFiber.evaluate (yonedaGrp.map (p ≫ ρ)) A (Over.mk b)).obj y =
        (Stack.grothendieckPrecomp (Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
          (forget₂ GrpCat MonCat ⋙ MonCat.toCat))) A.action).obj
            (Z.obj (op (Over.mk (𝟙 U)))) := by
    rw [yonedaGrp.map_comp]
    refine exists_evaluate_of_family_aut (yonedaGrp.map ρ) A (Over.mk b) (Over.map b)
      (Over.iteratedSliceForward (Over.mk b)) hN Z hZ (yonedaGrp.map p) σ hσ ?_
    intro W g
    have hp : (yonedaGrp.map p).app _ g = g ^ n :=
      comp_locallyConstantPow T' m _ n (fun _ => rfl) g
    rw [hp]
    exact hlabel W g
  obtain ⟨y, hy⟩ := key
  obtain ⟨i, y', hy'⟩ := exists_stage_evaluate_of_isogeny hT' (p ≫ ρ) hi A (Over.mk b) y
  exact ⟨i, y', hy'.trans hy⟩
end HodgeAtoms.HomotopyFixedFiber
