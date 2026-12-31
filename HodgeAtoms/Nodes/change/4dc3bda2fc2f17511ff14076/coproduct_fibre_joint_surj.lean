module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_iso_presheaf
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_summand_rep
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.AlgebraicGeometry.Limits
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_summand_rep.api
import TauCeti.AlgebraicGeometry.Limits.Coproduct

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v

/-- The composites of etale atlases of the representing spaces of the summands with the
isomorphisms to the summand iso-class presheaves and with the summand inclusion morphisms
are jointly surjective after every base change to a scheme: a point of a scheme mapping to
the coproduct iso-class presheaf factors, at that point, through a single summand. -/
@[blueprint "coproduct_fibre_joint_surj"]
theorem coproductFibre_jointSurj {X : StackInGroupoids.{u}} {I : Type v} [Small.{u} I]
    (U : I → Scheme.{u})
    (q : ∀ i, (schemeStack (U i)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (qσ : (schemeStack (∐ U)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (η : ∀ i, @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (U i)).toSchPseudofunctor) (G := X.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp (schemeStackMap (Limits.Sigma.ι U i)) qσ) (q i))
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (hRi : ∀ i, SpaceRep (q i) t)
    {A : I → Scheme.{u}} (aA : ∀ i, yoneda.obj (A i) ⟶ (hRi i).space)
    (haA : ∀ i, EtaleAtlas (aA i))
    (e : ∀ i, (hRi i).space ≅ coproductFibreIsoPresheaf (q i) t)
    (m : ∀ i, coproductFibreIsoPresheaf (q i) t ⟶ coproductFibreIsoPresheaf qσ t)
    (hm : ∀ i {b : Scheme.{u}ᵒᵖ} (r : coproductFibreRep (q i) t b),
      (m i).app b (isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (q i) t v)
          (fun b => twoFibreProductMapId (q i) t b)
          (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso (q i) t v w (v ≫ w) rfl) (coproductFibreRepObj r)) =
        isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qσ t v)
          (fun b => twoFibreProductMapId qσ t b)
          (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso qσ t v w (v ≫ w) rfl)
          (coproductFibreRepObj (coproductFibreSummandRep U (q i) qσ (η i) t r)))
    (ha : ∀ i, MorphismProperty.presheaf @Etale (aA i ≫ (e i).hom ≫ m i)) :
    ∀ {S : Scheme.{u}} (g : yoneda.obj S ⟶ coproductFibreIsoPresheaf qσ t) (x : S),
      ∃ i, x ∈ Set.range ((ha i).rep.snd g) := by
  intro S g x
  classical
  -- Restrict `g` to the residue field at `x`.
  set can : Spec (S.residueField x) ⟶ S := S.fromSpecResidueField x with hcan
  set z := g.app (Opposite.op (Spec (S.residueField x))) can with hz
  -- A representative of `z` for the coproduct.
  set cσ := coproductFibreObjOfIsoClass qσ t z with hcσ
  set rσ := coproductFibreRepOfObj cσ with hrσ
  have hrz : isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qσ t v)
        (fun b => twoFibreProductMapId qσ t b)
        (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso qσ t v w (v ≫ w) rfl)
        (coproductFibreRepObj rσ) = z := by
    obtain ⟨eiso⟩ := coproductFibreRepObj_ofObj_iso cσ
    rw [← isoClass_coproductFibreObjOfIsoClass qσ t z]
    exact (isoClass_eq_iff _ _ _).2 ⟨eiso⟩
  -- The first leg of `rσ` factors through a summand.
  obtain ⟨i, hirange⟩ :=
    TauCeti.AlgebraicGeometry.exists_range_subset_range_sigmaι U rσ.1
  haveI : IsOpenImmersion (Limits.Sigma.ι U i) := (sigmaOpenCover U).map_prop i
  obtain ⟨φi, hφi⟩ : ∃ φi : Spec (S.residueField x) ⟶ U i, φi ≫ Limits.Sigma.ι U i = rσ.1 :=
    ⟨IsOpenImmersion.lift (Limits.Sigma.ι U i) rσ.1 hirange,
      IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨φ, ψ, α⟩ := rσ
  have hφi' : φi ≫ Limits.Sigma.ι U i = φ := hφi
  subst φ
  -- Hence `z` comes from a summand representative.
  set ptφi := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (U i)) (Opposite.op (Spec (S.residueField x)))).symm φi with hptφi
  set ηcomp := (Cat.Hom.toNatIso
    (Pseudofunctor.StrongTrans.isoApp (η i) ⟨(Opposite.op (Spec (S.residueField x)))⟩)).app ptφi with hηcomp
  set eeq := eqToIso (congrArg ((qσ.app ⟨(Opposite.op (Spec (S.residueField x)))⟩).toFunctor.obj)
    (schemeStackMap_app_obj_point (Limits.Sigma.ι U i) φi)) with heeqdef
  set iso_i := ηcomp.symm ≪≫ eeq ≪≫ α with hisodef
  set r : coproductFibreRep (q i) t (Opposite.op (Spec (S.residueField x))) := ⟨φi, ψ, iso_i⟩ with hrdef
  have key : ∀ {C : Type (u + 1)} [Category.{u, u + 1} C] {W X Y Z : C} (a : X ≅ Y) (b : X ≅ Z)
      (c : Y ≅ W), a.symm ≪≫ b ≪≫ (b.symm ≪≫ a ≪≫ c) = c := by
    intro C _ W X Y Z a b c
    ext
    simp
  have hsummiso : eeq.symm ≪≫ ηcomp ≪≫ iso_i = α := key eeq ηcomp α
  have hsumm : coproductFibreSummandRep U (q i) qσ (η i) t r
      = ⟨φi ≫ Limits.Sigma.ι U i, ψ, α⟩ := by
    rw [coproductFibreSummandRep_def]
    congr 1
    congr 1
  have hrrep : isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qσ t v)
        (fun b => twoFibreProductMapId qσ t b)
        (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso qσ t v w (v ≫ w) rfl)
        (coproductFibreRepObj (coproductFibreSummandRep U (q i) qσ (η i) t r)) = z := by
    rw [hsumm]
    exact hrz
  have hmz : (m i).app (Opposite.op (Spec (S.residueField x)))
      (isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (q i) t v)
        (fun b => twoFibreProductMapId (q i) t b)
        (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso (q i) t v w (v ≫ w) rfl)
        (coproductFibreRepObj r)) = z := by
    rw [hm i r]
    exact hrrep
  -- Lift the corresponding point of the representing space through its étale atlas.
  set w := isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (q i) t v)
    (fun b => twoFibreProductMapId (q i) t b)
    (fun v w' => TauCeti.Stack.twoFiberProduct.mapCompIso (q i) t v w' (v ≫ w') rfl)
    (coproductFibreRepObj r) with hwdef
  set s_elem := ((e i).inv.app (Opposite.op (Spec (S.residueField x)))) w with hsdef
  set gK : yoneda.obj (Spec (S.residueField x)) ⟶ (hRi i).space :=
    yonedaEquiv.symm s_elem with hgKdef
  set W := (haA i).relativelyRepresentable.pullback gK with hWdef
  set πA : W ⟶ A i := (haA i).relativelyRepresentable.fst' gK with hπAdef
  set πK : W ⟶ Spec (S.residueField x) :=
    (haA i).relativelyRepresentable.snd gK with hπKdef
  obtain ⟨ptK⟩ : Nonempty (Spec (S.residueField x)) := inferInstance
  obtain ⟨wpt, -⟩ := ((haA i).surjective_snd gK).surj ptK
  obtain ⟨L, αL, βL, hLne, hcompat⟩ :
      ∃ (L : Scheme.{u}) (αL : L ⟶ A i) (βL : L ⟶ Spec (S.residueField x)), Nonempty L ∧
        yoneda.map αL ≫ (aA i ≫ (e i).hom ≫ m i) = yoneda.map (βL ≫ can) ≫ g := by
    refine ⟨Spec (W.residueField wpt), W.fromSpecResidueField wpt ≫ πA,
      W.fromSpecResidueField wpt ≫ πK, inferInstance, ?_⟩
    have hew : (e i).hom.app (Opposite.op (Spec (S.residueField x))) s_elem = w := by
      simp [hsdef]
    have hKeq : gK ≫ (e i).hom ≫ m i = yoneda.map can ≫ g := by
      apply yonedaEquiv.injective
      simp only [yonedaEquiv_comp, yonedaEquiv_yoneda_map, hgKdef, Equiv.apply_symm_apply]
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
      rw [hew, ← hz]
      exact hmz
    have hA : yoneda.map (W.fromSpecResidueField wpt ≫ πA) ≫ aA i
        = yoneda.map (W.fromSpecResidueField wpt ≫ πK) ≫ gK := by
      have hp := (haA i).relativelyRepresentable.isPullback' gK
      calc yoneda.map (W.fromSpecResidueField wpt ≫ πA) ≫ aA i
          = yoneda.map (W.fromSpecResidueField wpt) ≫ (yoneda.map πA ≫ aA i) := by
            simp only [Functor.map_comp, Category.assoc]
        _ = yoneda.map (W.fromSpecResidueField wpt) ≫ (yoneda.map πK ≫ gK) := by
            rw [hπAdef, hπKdef]
            exact congrArg (fun f => yoneda.map (W.fromSpecResidueField wpt) ≫ f) hp.w
        _ = yoneda.map (W.fromSpecResidueField wpt ≫ πK) ≫ gK := by
            simp only [Functor.map_comp, Category.assoc]
    calc yoneda.map (W.fromSpecResidueField wpt ≫ πA) ≫ (aA i ≫ (e i).hom ≫ m i)
        = (yoneda.map (W.fromSpecResidueField wpt ≫ πA) ≫ aA i) ≫ (e i).hom ≫ m i := by
          simp only [Category.assoc]
      _ = (yoneda.map (W.fromSpecResidueField wpt ≫ πK) ≫ gK) ≫ (e i).hom ≫ m i := by
          rw [hA]
      _ = yoneda.map (W.fromSpecResidueField wpt ≫ πK) ≫ (yoneda.map can ≫ g) := by
          rw [← hKeq]
          simp only [Category.assoc]
      _ = yoneda.map ((W.fromSpecResidueField wpt ≫ πK) ≫ can) ≫ g := by
          simp only [← Category.assoc, ← Functor.map_comp]
  obtain ⟨ptL⟩ := hLne
  -- Lift to the represented pullback along `g`.
  set ℓ : L ⟶ (ha i).rep.pullback g := (ha i).rep.lift' αL (βL ≫ can) hcompat with hℓ
  refine ⟨i, ℓ ptL, ?_⟩
  have hpt : (ha i).rep.snd g (ℓ ptL) = x := by
    rw [← Scheme.Hom.comp_apply, hℓ, (ha i).rep.lift'_snd αL (βL ≫ can) hcompat,
      Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply x (βL ptL)
  exact hpt

end HodgeAtoms.Stack
