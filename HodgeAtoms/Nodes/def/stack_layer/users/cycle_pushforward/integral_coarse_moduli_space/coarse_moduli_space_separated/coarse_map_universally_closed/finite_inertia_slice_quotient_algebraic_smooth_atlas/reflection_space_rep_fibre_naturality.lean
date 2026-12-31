module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.morphism_representable
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.iso_class_presheaf_two_fibre_product_isSheaf_of_thin
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.map_isoClass
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.isoClass
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.fppf_single_cover_separated

/-!
# Naturality of the normalized fibre equivalences

Step of `finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_space_rep_fibre`:
given the chart point `z` and the family of fibre functors of `..._fibre_equiv_normalized`
(each an equivalence, lying over `q`, and pinned to `z` by a native isomorphism at chart
points), the family is compatible with restriction along a morphism of test schemes: lift
the restricted point along the étale chart `π` locally, compare both pullbacks to the
pullback of `z`, and descend the resulting isomorphism by the prestack property and
uniqueness (the equivalences at every test scheme give thinness of every fibre).
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Naturality of normalized fibre equivalences: given the chart point `z` and a family of
fibre functors which are equivalences lying over `q` and pinned to `z` at chart points by
native isomorphisms, they are compatible with restriction along any `v : b ⟶ b'`. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_space_rep_fibre_naturality"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_spaceRep_fibreNaturality
    (W0 : StackInGroupoids.{u}) (Ua : Scheme.{u})
    (p : (schemeStack Ua).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor)
    (𝒳 : StackOver (⊤_ Scheme.{u}))
    (h𝒳 : 𝒳.X = W0)
    (pOver : StackOver.Hom (schemeOverStack (Over.mk (Limits.terminal.from Ua))) 𝒳)
    (hlink : HEq pOver.left p)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : B.Contains (⊤_ Scheme.{u})) (hUa : B.Contains Ua)
    (T : Scheme.{u}) (hT : B.Contains T)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor)
    (t𝒳 : (schemeStack T).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (ht𝒳eq : HEq t𝒳 t)
    (ht𝒳 : ∀ (S : Scheme.{u}) (h : S ⟶ T),
      𝒳.str ((t𝒳.app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨h⟩⟩)) =
        h ≫ Limits.terminal.from T)
    (y : Over (Over.left (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T))) ⥤
      (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.obj)
    (hy : y ⋙ (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p =
      Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom)
    (hylink : ∀ W, (StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳).obj
        (y.obj W) =
      (StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
        (Limits.terminal.from T) t𝒳 ht𝒳).obj W)
    (G : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ ⥤ Type u)
    (hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T hT G)
    (hequiv : Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
      (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT
          (Limits.terminal.from T)).hom)
        (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
        (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p
        y
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)))
      (Stacks.CategoryTheory.presheafOfCategories (G ⋙ typeToCat)).p))
    (F : SchemePresheaf.{u}) (hF : Spaces.IsAlgebraicSpace F)
    (q : F ⟶ yoneda.obj T) (π : EtalePresentation F) (hπ : B.Contains π.U)
    (hiso : Nonempty ((StacksBridge.spaceRestriction B T hT F q).toFunctor ≅ G))
    (hlarge : ∀ (B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB' : B'.Contains (⊤_ Scheme.{u}))
      (hBB' : Stacks.AlgebraicGeometry.IsContained (τ := Stacks.AlgebraicGeometry.CoveringTopology.fppf) B B')
      (hT' : B'.Contains T)
      (y' : Over (Over.left (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T))) ⥤
        (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.obj)
      (hy' : y' ⋙ (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p =
        Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
      (hylink' : ∀ W, (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).obj
          (y'.obj W) =
        (StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
          (Limits.terminal.from T) t𝒳 ht𝒳).obj W),
      Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
        (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT'
            (Limits.terminal.from T)).hom)
          (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
          (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p
          y'
          (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
            (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)))
        (Stacks.CategoryTheory.presheafOfCategories
          ((StacksBridge.spaceRestriction B' T hT' F q).toFunctor ⋙ typeToCat)).p)) :
    ∀ (z : CategoricalPullback (p.app ⟨op π.U⟩).toFunctor (t.app ⟨op π.U⟩).toFunctor)
      (e : ∀ b : Scheme.{u}ᵒᵖ, (Pseudofunctor.ofPresheaf F).obj ⟨b⟩ ⥤
        CategoricalPullback (p.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      (∀ b, (e b).IsEquivalence) →
      (∀ (b : Scheme.{u}ᵒᵖ) (x : F.obj b) (V : Scheme.{u}) (s : V ⟶ b.unop) (l : V ⟶ π.U),
        F.map s.op x = π.a.app (op V) l →
          Nonempty ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t s.op).obj
            ((e b).obj (show ULift.{u + 1} (Discrete (F.obj b)) from ⟨⟨x⟩⟩)) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t l.op).obj z)) →
      ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b'),
        Nonempty (((Pseudofunctor.ofPresheaf F).map v.toLoc).toFunctor ⋙ e b' ≅
          e b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t v) := by
  classical
  intro z e he hpin
  -- The pullback fibres and their restriction maps, as in the iso-class sheaf lemma.
  let D : Scheme.{u}ᵒᵖ → Type (u + 1) := fun b =>
    CategoricalPullback (p.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor
  let M : ∀ {b b' : Scheme.{u}ᵒᵖ}, (b ⟶ b') → (D b ⥤ D b') :=
    fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t v
  let mId : ∀ b, M (𝟙 b) ≅ 𝟭 (D b) := fun b => twoFibreProductMapId.{u, u + 1} p t b
  let mComp : ∀ {b₀ b₁ b₂ : Scheme.{u}ᵒᵖ} (v : b₀ ⟶ b₁) (w : b₁ ⟶ b₂),
      M (v ≫ w) ≅ M v ⋙ M w :=
    fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} p t v w (v ≫ w) rfl
  -- Thinness of the pullback fibres, from the equivalences `e b`.
  have hthin : ∀ (b : Scheme.{u}ᵒᵖ) (c d : D b), Subsingleton (c ⟶ d) := by
    intro b c d
    haveI := he b
    constructor
    intro f g
    exact (e b).asEquivalence.inverse.map_injective (Subsingleton.elim _ _)
  -- Smallness of the iso-class quotients, from essential surjectivity of `e b`.
  have hsmall : ∀ b : Scheme.{u}ᵒᵖ,
      Small.{u, u + 1} (_root_.Quotient (isIsomorphicSetoid (D b))) := by
    intro b
    haveI := he b
    apply small_of_surjective
      (f := fun x : F.obj b => Quotient.mk (isIsomorphicSetoid (D b))
        ((e b).obj (show ULift.{u + 1} (Discrete (F.obj b)) from ⟨⟨x⟩⟩)))
    intro q
    obtain ⟨c, rfl⟩ := Quotient.exists_rep q
    let X := (e b).asEquivalence.inverse.obj c
    exact ⟨X.down.as, Quotient.sound ⟨(e b).asEquivalence.counitIso.app c⟩⟩
  haveI : ∀ b : Scheme.{u}ᵒᵖ, Small.{u, u + 1} (_root_.Quotient (isIsomorphicSetoid (D b))) := hsmall
  have hP : Presieve.IsSheaf Scheme.fppfTopology (isoClassPresheaf D M mId mComp) :=
    iso_class_presheaf_two_fibre_product_isSheaf_of_thin p t hthin
  intro b b' v
  -- Pointwise iso class equality, descended from an étale chart lift.
  have hpoint : ∀ X : (Pseudofunctor.ofPresheaf F).obj ⟨b⟩,
      Nonempty ((((Pseudofunctor.ofPresheaf F).map v.toLoc).toFunctor ⋙ e b').obj X ≅
        (e b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t v).obj X) := by
    intro X
    -- The two objects, in the fibre over `b'`.
    let x : F.obj b := X.down.as
    let A : D b' := (e b').obj (show ULift.{u + 1} (Discrete (F.obj b')) from ⟨⟨F.map v x⟩⟩)
    let Bobj : D b' :=
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t v).obj
        ((e b).obj (show ULift.{u + 1} (Discrete (F.obj b)) from ⟨⟨x⟩⟩))
    -- Lift `F.map v x` to the étale chart, locally.
    let gy : yoneda.obj b'.unop ⟶ F := yonedaEquiv.symm (F.map v x)
    let hf := π.isEtaleAtlas.relativelyRepresentable
    let V : Scheme.{u} := hf.pullback gy
    let s : V ⟶ b'.unop := hf.snd gy
    let l : V ⟶ π.U := hf.fst' gy
    have hs_surj : Surjective s := π.isEtaleAtlas.surjective_snd gy
    have hs_etale : Etale s := π.isEtaleAtlas.etale_snd gy
    have hEq1 : F.map s.op (F.map v x) = π.a.app (op V) l := by
      have hw : hf.fst gy ≫ π.a = yoneda.map s ≫ gy := hf.w gy
      rw [← hf.map_fst' gy] at hw
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hw (op V)) (𝟙 V)
      have h2 : gy.app (op V) s = F.map s.op (F.map v x) :=
        yonedaEquiv_symm_app_apply (F.map v x) (op V) s
      have hlapp : (hf.fst gy).app (op V) (𝟙 V) = l := by
        rw [← hf.map_fst' gy]
        show (𝟙 V) ≫ l = l
        exact Category.id_comp l
      rw [← h2]
      simpa [hlapp] using h1.symm
    have hEq2 : F.map (s ≫ v.unop).op x = π.a.app (op V) l := by
      have e1 : (s ≫ v.unop).op = v ≫ s.op := by simp
      rw [e1]
      have hcomp := ConcreteCategory.congr_hom (F.map_comp v s.op) x
      exact hcomp.trans hEq1
    obtain ⟨pin1⟩ := hpin b' (F.map v x) V s l hEq1
    obtain ⟨pin2⟩ := hpin b x V (s ≫ v.unop) l hEq2
    -- Both pullbacks to `V` are isomorphic to the pullback of `z` along `l`.
    have hisoB : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t s.op).obj Bobj ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t l.op).obj z :=
      ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} p t v s.op (v ≫ s.op) rfl).symm.app
        ((e b).obj (show ULift.{u + 1} (Discrete (F.obj b)) from ⟨⟨x⟩⟩))).trans pin2
    have hisoAB : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t s.op).obj A ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t s.op).obj Bobj :=
      pin1.trans hisoB.symm
    have hV : isoClass M mId mComp ((M s.op).obj A) =
        isoClass M mId mComp ((M s.op).obj Bobj) :=
      (isoClass_eq_iff M mId mComp).mpr ⟨hisoAB⟩
    haveI : Etale s := hs_etale
    have hinj := fppf_single_cover_separated (p := s) inferInstance inferInstance hs_surj hP
    have hglob : isoClass M mId mComp A = isoClass M mId mComp Bobj :=
      hinj (by
        show (isoClassPresheaf D M mId mComp).map s.op (isoClass M mId mComp A) =
          (isoClassPresheaf D M mId mComp).map s.op (isoClass M mId mComp Bobj)
        rw [map_isoClass M mId mComp s.op A, map_isoClass M mId mComp s.op Bobj]
        exact hV)
    exact (isoClass_eq_iff M mId mComp).mp hglob
  refine ⟨NatIso.ofComponents (fun X => Classical.choice (hpoint X)) ?_⟩
  intro X Y φ
  exact (hthin b' _ _).allEq _ _

end HodgeAtoms.Stack
