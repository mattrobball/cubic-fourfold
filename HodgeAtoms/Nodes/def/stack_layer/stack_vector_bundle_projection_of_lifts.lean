module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_vector_bundle_projection
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.stack_vector_bundle_projection.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_module_of_fppf_local
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.stack_fibre_lift_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.stack_fibre_lift_presheaf_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.stack_dense_subsite_module_extension
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- A faithful morphism of stacks in groupoids whose lifts over a generating full subcategory of
the target are the sections of a module of rank `r` there is a rank-`r` vector bundle
projection. -/
@[blueprint "stack_vector_bundle_projection_of_lifts"]
theorem isStackVectorBundleProjection_of_lifts {V W : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom V W) [(Pseudofunctor.CoGrothendieck.map g).Faithful] (r : ℕ)
    {C : Type (u + 1)} [Category.{u} C]
    (Φ : C ⥤ W.toSchPseudofunctor.CoGrothendieck) [Φ.Full] [Φ.Faithful]
    (hsieve : ∀ (c : C) (w : W.toSchPseudofunctor.CoGrothendieck), (w ⟶ Φ.obj c) →
      ∃ c' : C, Nonempty (Φ.obj c' ≅ w))
    (hcover : ∀ w : W.toSchPseudofunctor.CoGrothendieck, ∃ (c : C) (m : Φ.obj c ⟶ w),
      Flat m.base ∧ LocallyOfFinitePresentation m.base ∧ Surjective m.base)
    (b : C ⥤ Scheme.{u})
    (hb : Φ ⋙ Pseudofunctor.CoGrothendieck.forget W.toSchPseudofunctor = b)
    (E : PresheafOfModules.{u} (b.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat))
    (hE : ∀ c : C, ∃ L : FiniteLocallyFreeSheaf (b.obj c),
      (∀ t : b.obj c, L.rank t = r) ∧
      Nonempty ((PresheafOfModules.pushforward₀ (Over.forget c)
          (b.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat)).obj E ≅
        (PresheafOfModules.pushforward₀ (Over.post b (X := c)) _).obj L.obj.bigPresheaf))
    (lift : ∀ c : C, E.presheaf.obj (op c) → V.toSchPseudofunctor.CoGrothendieck)
    (β : ∀ (c : C) (s : E.presheaf.obj (op c)),
      (Pseudofunctor.CoGrothendieck.map g).obj (lift c s) ≅ Φ.obj c)
    (hsurj : ∀ (c : C) (v : V.toSchPseudofunctor.CoGrothendieck)
      (γ : (Pseudofunctor.CoGrothendieck.map g).obj v ≅ Φ.obj c),
      ∃ (s : E.presheaf.obj (op c)) (m : v ⟶ lift c s),
        (Pseudofunctor.CoGrothendieck.map g).map m ≫ (β c s).hom = γ.hom)
    (hres : ∀ (c c' : C) (k : c' ⟶ c) (s : E.presheaf.obj (op c))
      (s' : E.presheaf.obj (op c')),
      (∃ m : lift c' s' ⟶ lift c s,
        (Pseudofunctor.CoGrothendieck.map g).map m ≫ (β c s).hom = (β c' s').hom ≫ Φ.map k) ↔
        E.presheaf.map k.op s = s') :
    IsStackVectorBundleProjection g r := by
  subst hb
  let p := Pseudofunctor.CoGrothendieck.map g
  have : p.Faithful := inferInstanceAs (Pseudofunctor.CoGrothendieck.map g).Faithful
  let FV := Pseudofunctor.CoGrothendieck.forget V.toSchPseudofunctor
  let FW := Pseudofunctor.CoGrothendieck.forget W.toSchPseudofunctor
  let K := FW.restrictedTopology Scheme.fppfTopology
  have := V.isFiberedInGroupoids
  have := W.isFiberedInGroupoids
  -- lifts of arrows along `p`
  have hcart : ∀ ⦃v v' v'' : V.toSchPseudofunctor.CoGrothendieck⦄ (m : v' ⟶ v) (m'' : v'' ⟶ v)
      (s : p.obj v'' ⟶ p.obj v'), p.map m'' = s ≫ p.map m →
      ∃ n : v'' ⟶ v', n ≫ m = m'' ∧ p.map n = s := by
    intro v v' v'' m m'' s h
    have h₀ : (show v''.base ⟶ v'.base from s.base) ≫ m.base = m''.base :=
      (congrArg Pseudofunctor.CoGrothendieck.Hom.base h).symm
    obtain ⟨n, hn, hn'⟩ := StackBigFlatSite.factor_over V.toSchPseudofunctor V.isGroupoid m'' m
      _ h₀
    refine ⟨n, hn', ?_⟩
    have : FW.IsHomLift (p.map m).base (p.map m) := IsHomLift.map FW (p.map m)
    have := Functor.IsFiberedInGroupoids.isStronglyCartesian (p := FW) (p.map m).base (p.map m)
    have : FW.IsHomLift s.base s := IsHomLift.map FW s
    have : FW.IsHomLift s.base (p.map n) := by
      have e : (p.map n).base = s.base := hn
      rw [← e]
      exact IsHomLift.map FW (p.map n)
    exact Functor.IsStronglyCartesian.ext FW (p.map m).base (p.map m) s.base
      (by rw [← p.map_comp, hn', h])
  have hlift : ∀ (v : V.toSchPseudofunctor.CoGrothendieck)
      (w : W.toSchPseudofunctor.CoGrothendieck) (k : w ⟶ p.obj v),
      ∃ (v' : V.toSchPseudofunctor.CoGrothendieck) (γ : p.obj v' ≅ w) (m : v' ⟶ v),
        p.map m = γ.hom ≫ k := by
    intro v w k
    let kb : w.base ⟶ v.base := k.base
    let m : (⟨w.base, (V.toSchPseudofunctor.map kb.op.toLoc).toFunctor.obj v.fiber⟩ :
        V.toSchPseudofunctor.CoGrothendieck) ⟶ v := ⟨kb, 𝟙 _⟩
    have h₀ : 𝟙 w.base ≫ k.base = (p.map m).base := Category.id_comp _
    obtain ⟨j, hj, hjk⟩ := StackBigFlatSite.factor_over W.toSchPseudofunctor W.isGroupoid
      (p.map m) k (𝟙 w.base) h₀
    have : FW.IsHomLift (𝟙 w.base) j := by
      rw [← hj]
      exact IsHomLift.map FW j
    have := Functor.IsFiberedInGroupoids.isStronglyCartesian (p := FW) (𝟙 w.base) j
    have : IsIso j := Functor.IsStronglyCartesian.isIso_of_base_isIso FW (𝟙 w.base) j
    exact ⟨_, asIso j, m, hjk.symm⟩
  obtain ⟨Q, cls, hsurjQ, hmap⟩ := exists_fibreLiftPresheaf p hcart hlift
  have hQ : Presieve.IsSheaf K Q := isSheaf_fibreLifts g Q cls hsurjQ hmap
  -- sections of `E` are the lifts of the generators
  let σ : ∀ c : C, E.presheaf.obj (op c) → Q.obj (op (Φ.obj c)) :=
    fun c s => cls (lift c s) (Φ.obj c) (β c s)
  have σ_surj : ∀ c, Function.Surjective (σ c) := by
    intro c x
    obtain ⟨v, γ, rfl⟩ := hsurjQ _ x
    obtain ⟨s, m, hm⟩ := hsurj c v γ
    refine ⟨s, ?_⟩
    have e := (hmap _ _ (𝟙 _) (lift c s) (β c s) v γ).2 ⟨m, hm.trans (Category.comp_id _).symm⟩
    rw [op_id, Functor.map_id_apply] at e
    exact e
  have σ_nat : ∀ (c c' : C) (k : c' ⟶ c) (s : E.presheaf.obj (op c)),
      Q.map (Φ.map k).op (σ c s) = σ c' (E.presheaf.map k.op s) := fun c c' k s =>
    (hmap _ _ (Φ.map k) (lift c s) (β c s) (lift c' _) (β c' _)).2
      ((hres c c' k s _).2 rfl)
  have σ_inj : ∀ c, Function.Injective (σ c) := by
    intro c s s' h
    have e : Q.map (𝟙 (Φ.obj c)).op (σ c s) = σ c s' := by
      rw [op_id, Functor.map_id_apply]
      exact h
    obtain ⟨m, hm⟩ := (hmap _ _ (𝟙 _) (lift c s) (β c s) (lift c s') (β c s')).1 e
    have := (hres c c (𝟙 c) s s').1 ⟨m, by rw [Φ.map_id]; exact hm⟩
    rw [op_id, E.presheaf.map_id] at this
    exact this
  let σE : ∀ c : C, E.presheaf.obj (op c) ≃ Q.obj (op (Φ.obj c)) :=
    fun c => Equiv.ofBijective (σ c) ⟨σ_inj c, σ_surj c⟩
  -- a flat surjective arrow, locally of finite presentation, is a cover
  have hmem : ∀ (w z : W.toSchPseudofunctor.CoGrothendieck) (m : z ⟶ w), Flat m.base →
      LocallyOfFinitePresentation m.base → Surjective m.base →
      Sieve.generate (Presieve.singleton m) ∈ K w := by
    intro w z m h₁ h₂ h₃
    refine Functor.mem_restrictedTopology_of_functorPushforward_mem ?_
    have hc : Presieve.ofArrows (fun _ : PUnit.{u + 1} => z.base) (fun _ => m.base) ∈
        Scheme.fppfPrecoverage w.base :=
      (Scheme.ofArrows_mem_precoverage_iff _).2
        ⟨fun x => ⟨PUnit.unit, h₃.surj x⟩, fun _ => ⟨h₁, h₂⟩⟩
    refine Scheme.fppfTopology.superset_covering ?_ (Precoverage.generate_mem_toGrothendieck hc)
    refine (Sieve.generate_le_iff _ _).2 ?_
    rintro _ _ ⟨i⟩
    exact ⟨z, m, 𝟙 _, Sieve.le_generate _ _ _ (Presieve.singleton_self m),
      (Category.id_comp _).symm⟩
  have hsmall : ∀ w, Small.{u} (Q.obj w) := by
    rintro ⟨w⟩
    obtain ⟨c, m, h₁, h₂, h₃⟩ := hcover w
    refine small_of_injective (f := fun x => (σE c).symm (Q.map m.op x)) ?_
    intro x y h
    have h' := (σE c).symm.injective h
    refine (hQ _ (hmem w _ m h₁ h₂ h₃)).isSeparatedFor.ext ?_
    rintro Y f ⟨Z, a, m', ⟨⟩, rfl⟩
    rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, h']
  let G : W.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ Type u := FunctorToTypes.shrink.{u} Q
  have hG : Presieve.IsSheaf K G := by
    have i : Q ≅ G ⋙ uliftFunctor.{u + 1} :=
      NatIso.ofComponents (fun w => ((equivShrink.{u} (Q.obj w)).trans Equiv.ulift.symm).toIso)
        (fun {w w'} k => by
          ext x
          apply ULift.ext
          change equivShrink.{u} _ (Q.map k x) =
            equivShrink.{u} _ (Q.map k ((equivShrink.{u} (Q.obj w)).symm (equivShrink.{u} _ x)))
          rw [Equiv.symm_apply_apply])
    exact (Presieve.isSheaf_comp_uliftFunctor_iff K).1 (Presieve.isSheaf_iso K i hQ)
  have hG' : Presheaf.IsSheaf K G := (isSheaf_iff_isSheaf_of_type K G).2 hG
  have eNat : Φ.op ⋙ G ≅ E.presheaf ⋙ forget AddCommGrpCat.{u} :=
    NatIso.ofComponents
      (fun c => ((equivShrink.{u} (Q.obj (op (Φ.obj c.unop)))).symm.trans (σE c.unop).symm).toIso)
      (fun {c c'} k => by
        ext x
        obtain ⟨y, rfl⟩ := (equivShrink.{u} (Q.obj (op (Φ.obj c.unop)))).surjective x
        obtain ⟨s, rfl⟩ := (σE c.unop).surjective y
        change (σE c'.unop).symm ((equivShrink.{u} _).symm (equivShrink.{u} _
            (Q.map (Φ.map k.unop).op
              ((equivShrink.{u} _).symm (equivShrink.{u} _ (σE c.unop s)))))) =
          E.presheaf.map k ((σE c.unop).symm ((equivShrink.{u} _).symm
            (equivShrink.{u} _ (σE c.unop s))))
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
          Equiv.symm_apply_eq]
        exact σ_nat c.unop c'.unop k.unop s)
  -- the module on the generators extends to the whole site
  have : Φ.IsCoverDense K := ⟨fun w => by
    obtain ⟨c, m, h₁, h₂, h₃⟩ := hcover w
    refine K.superset_covering ?_ (hmem w _ m h₁ h₂ h₃)
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨⟩
    exact Presieve.in_coverByImage Φ m⟩
  let J := Φ.inducedTopology K
  have hN : Presheaf.IsSheaf J E.presheaf := by
    refine Presheaf.isSheaf_of_isSheaf_comp J E.presheaf (forget AddCommGrpCat.{u}) ?_
    exact (Presheaf.isSheaf_of_iso_iff eNat).1 (Φ.op_comp_isSheaf J K ⟨G, hG'⟩)
  let R := TauCeti.SheafOfModules.ringCatSheaf
    (StackBigFlatSite.structureSheaf W.toSchPseudofunctor W.isGroupoid)
  let N : SheafOfModules.{u} ((Φ.sheafPushforwardContinuous RingCat.{u} J K).obj R) :=
    { val := E
      isSheaf := hN }
  obtain ⟨M, ⟨eM⟩, ⟨eN⟩⟩ :=
    exists_moduleExtension_of_denseSubsite J K Φ R G hG' N eNat
  -- the total category of `V` consists of the elements of the extended module
  let Sec := M.val.presheaf ⋙ forget AddCommGrpCat.{u}
  obtain ⟨e, he⟩ := exists_opEquivalence_elements_of_fibreLifts p Q cls hsurjQ hmap Sec
    (fun w => (eM.app (op w)).toEquiv.trans (equivShrink.{u} (Q.obj (op w))).symm)
    (fun w w' k x => by
      change (equivShrink.{u} (Q.obj (op w'))).symm (eM.hom.app (op w') (Sec.map k.op x)) =
        Q.map k.op ((equivShrink.{u} (Q.obj (op w))).symm (eM.hom.app (op w) x))
      have h : eM.hom.app (op w') (Sec.map k.op x) = G.map k.op (eM.hom.app (op w) x) :=
        NatTrans.naturality_apply eM.hom k.op x
      rw [h]
      exact (equivShrink.{u} (Q.obj (op w'))).symm_apply_apply _)
  -- a map of presheaves of modules is determined by its restriction along an equivalence
  have key : ∀ {A : Type (u + 1)} [Category.{u} A] {B : Type (u + 1)} [Category.{u} B]
      (F : A ⥤ B) [F.IsEquivalence] {R' : Bᵒᵖ ⥤ RingCat.{u}}
      (P P' : PresheafOfModules.{u} R') (ψ : F.op ⋙ P.presheaf ≅ F.op ⋙ P'.presheaf),
      (∀ (a : A) (t : R'.obj (op (F.obj a))) (y : P.obj (op (F.obj a))),
        (show P'.obj (op (F.obj a)) from ψ.hom.app (op a) (t • y)) =
          t • (show P'.obj (op (F.obj a)) from ψ.hom.app (op a) y)) →
      Nonempty (P ≅ P') := by
    intro A _ B _ F _ R' P P' ψ hψ
    obtain ⟨χ, hχ⟩ : ∃ χ : P.presheaf ≅ P'.presheaf,
        ∀ a, χ.hom.app (op (F.obj a)) = ψ.hom.app (op a) := by
      let H := (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj F.op
      refine ⟨H.preimageIso ψ, fun a => ?_⟩
      exact congrArg (fun t => t.app (op a)) (H.map_preimage ψ.hom)
    have lin : ∀ (z : Bᵒᵖ) (t : R'.obj z) (y : P.obj z),
        (show P'.obj z from χ.hom.app z (t • y)) = t • (show P'.obj z from χ.hom.app z y) := by
      intro z t y
      obtain ⟨a, ⟨i⟩⟩ : ∃ a, Nonempty (F.obj a ≅ z.unop) :=
        ⟨_, ⟨F.objObjPreimageIso z.unop⟩⟩
      have nat : ∀ y : P.obj z,
          (show P'.obj (op (F.obj a)) from
            χ.hom.app (op (F.obj a)) (P.presheaf.map i.hom.op y)) =
          P'.presheaf.map i.hom.op (χ.hom.app z y) := fun y =>
        NatTrans.naturality_apply χ.hom i.hom.op y
      have hinj : Function.Injective (P'.presheaf.map i.hom.op) := by
        intro y₁ y₂ h
        have := congrArg (P'.presheaf.map i.inv.op) h
        rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
          ← P'.presheaf.map_comp, ← op_comp, i.inv_hom_id, op_id, P'.presheaf.map_id] at this
        exact this
      have linψ : ∀ (s : R'.obj (op (F.obj a))) (y : P.obj (op (F.obj a))),
          (show P'.obj (op (F.obj a)) from χ.hom.app (op (F.obj a)) (s • y)) =
            s • (show P'.obj (op (F.obj a)) from χ.hom.app (op (F.obj a)) y) := by
        intro s y
        rw [hχ a]
        exact hψ a s y
      apply hinj
      refine (nat (t • y)).symm.trans ?_
      refine (congrArg (χ.hom.app (op (F.obj a))) (P.map_smul i.hom.op t y)).trans ?_
      refine (linψ _ _).trans ?_
      refine Eq.trans ?_ (P'.map_smul i.hom.op t _).symm
      exact congrArg _ (nat y)
    exact ⟨PresheafOfModules.isoMk (fun z => LinearEquiv.toModuleIso
      { toFun := χ.hom.app z
        invFun := χ.inv.app z
        map_add' := fun _ _ => map_add (χ.hom.app z).hom _ _
        map_smul' := fun t y => lin z t y
        left_inv := fun y => ConcreteCategory.congr_hom (χ.hom_inv_id_app z) y
        right_inv := fun y => ConcreteCategory.congr_hom (χ.inv_hom_id_app z) y })
      (fun {z z'} k => by
        ext y
        exact NatTrans.naturality_apply χ.hom k y)⟩
  have hloc : ∀ x : W.toSchPseudofunctor.CoGrothendieck,
      ∃ (I : Type u) (y : I → W.toSchPseudofunctor.CoGrothendieck) (f : ∀ i, y i ⟶ x)
        (L : ∀ i, FiniteLocallyFreeSheaf (y i).base),
        Presieve.ofArrows (fun i => (y i).base) (fun i => (f i).base) ∈
            Scheme.fppfPrecoverage x.base ∧
          (∀ i (t : (y i).base), (L i).rank t = r) ∧
          ∀ i, Nonempty ((PresheafOfModules.pushforward₀ (Over.forget (y i)) _).obj M.val ≅
            (PresheafOfModules.pushforward₀ (Over.post (X := y i) FW) _).obj
              (L i).obj.bigPresheaf) := by
    intro x
    obtain ⟨c, m, h₁, h₂, h₃⟩ := hcover x
    obtain ⟨L, hr, ⟨eL⟩⟩ := hE c
    refine ⟨PUnit.{u + 1}, fun _ => Φ.obj c, fun _ => m, fun _ => L,
      (Scheme.ofArrows_mem_precoverage_iff _).2
        ⟨fun t => ⟨PUnit.unit, h₃.surj t⟩, fun _ => ⟨h₁, h₂⟩⟩, fun _ => hr, fun _ => ?_⟩
    have : (Over.post (X := c) Φ).EssSurj := ⟨fun a => by
      obtain ⟨c', ⟨i⟩⟩ := hsieve c a.left a.hom
      refine ⟨Over.mk (Φ.preimage (i.hom ≫ a.hom)), ⟨Over.isoMk i ?_⟩⟩
      change i.hom ≫ a.hom = Φ.map (Φ.preimage (i.hom ≫ a.hom))
      rw [Φ.map_preimage]⟩
    have : (Over.post (X := c) Φ).IsEquivalence := { }
    let P := (PresheafOfModules.pushforward₀ (Over.forget (Φ.obj c)) R.obj).obj M.val
    let P' : PresheafOfModules.{u} ((Over.forget (Φ.obj c)).op ⋙ R.obj) :=
      (PresheafOfModules.pushforward₀ (Over.post (X := Φ.obj c) FW) _).obj L.obj.bigPresheaf
    let F := Over.post (X := c) Φ
    let a₁ := Functor.isoWhiskerLeft (Over.forget c).op
      ((PresheafOfModules.toPresheaf _).mapIso ((SheafOfModules.forget _).mapIso eN))
    let a₂ := (PresheafOfModules.toPresheaf _).mapIso eL
    let ψ : F.op ⋙ P.presheaf ≅ F.op ⋙ P'.presheaf := a₁ ≪≫ a₂
    refine key F P P' ψ (fun a t y => ?_)
    exact (congrArg (eL.hom.app (op a)) ((eN.hom.val.app (op a.left)).hom.map_smul t y)).trans
      ((eL.hom.app (op a)).hom.map_smul t _)
  obtain ⟨E', rfl, hr⟩ := exists_stackFiniteLocallyFree_of_fppf_local r M hloc
  exact (IsStackVectorBundleProjection.iff _ r).2 ⟨E', hr, e, he⟩

end HodgeAtoms.Stack
