module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Oka.Algebra.Category.ModuleCat.Sheaf.Free
public import Oka.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.presented_modules_closure
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules_public.associatedSheafFunctor

/-!
# Associated sheaf of modules on a ringed site with a terminal object

For a small ringed site `(C, J, R)` with a terminal object `T`, we construct the associated sheaf
of modules functor `associatedSheafFunctor R hT : ModuleCat (R(T)) ⥤ SheafOfModules R` left
adjoint to evaluation at `T`, show that every associated sheaf has a global presentation, reduce
presentability of kernels to fullness and kernel preservation of `associatedSheafFunctor`, and
prove gluing of a compatible isomorphism along a single-object covering.
-/

public noncomputable section

open CategoryTheory Limits Opposite

namespace HodgeAtoms.Stack

universe v

section AssociatedSheaf

variable {C : Type v} [SmallCategory C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{v}) {T : C} (hT : IsTerminal T)
  [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]



/-- The associated sheaf of a coproduct of copies of `R(T)` is isomorphic to `SheafOfModules.free I`. -/
def associatedSheafFreeIso (I : Type v) :
    (associatedSheafFunctor R hT).obj
      (∐ fun _ : I => ModuleCat.of (R.obj.obj (op T)) (R.obj.obj (op T))) ≅
      SheafOfModules.free (R := R) I := by
  have : (associatedSheafFunctor R hT).IsLeftAdjoint :=
    (associatedSheafAdjunction R hT).isLeftAdjoint
  let A := R.obj.obj (op T)
  let M₀ : ModuleCat.{v} A := ModuleCat.of A A
  let L := associatedSheafFunctor R hT
  let adj := associatedSheafAdjunction R hT
  have sec_ext : ∀ {F : SheafOfModules.{v} R} {s t : F.sections},
      s.val (op T) = t.val (op T) → s = t := by
    intro F s t h
    ext W
    have hs := s.property (hT.from W.unop).op
    have ht := t.property (hT.from W.unop).op
    rw [← hs, ← ht, h]
  have secOfTerm_val : ∀ (F : SheafOfModules.{v} R) (x : F.val.obj (op T)),
      (SheafOfModules.sectionOfTerminal hT F x).val (op T) = x := by
    intro F x
    change F.val.map (hT.from T).op x = x
    have h1 : (hT.from T).op = 𝟙 (op T) := congrArg Quiver.Hom.op (hT.hom_ext _ _)
    have hcongr := PresheafOfModules.map_apply_congr (R := R.obj) (M := F.val) h1 x
    have hid : F.val.map (𝟙 (op T)) x = x := by
      rw [F.val.map_id]
      rfl
    exact hcongr.trans hid
  let u₁ : (SheafOfModules.unit R).val.obj (op T) :=
    ((SheafOfModules.unit R).unitHomEquiv (𝟙 (SheafOfModules.unit R))).val (op T)
  let x₁ : (L.obj M₀).val.obj (op T) := adj.unit.app M₀ (1 : A)
  let homMap : M₀ ⟶ (SheafOfModules.evaluation R (op T)).obj (SheafOfModules.unit R) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton A ((SheafOfModules.unit R).val.obj (op T)) u₁)
  let hom : L.obj M₀ ⟶ SheafOfModules.unit R :=
    (adj.homEquiv M₀ (SheafOfModules.unit R)).symm homMap
  let inv : SheafOfModules.unit R ⟶ L.obj M₀ :=
    (L.obj M₀).unitHomEquiv.symm (SheafOfModules.sectionOfTerminal hT (L.obj M₀) x₁)
  have hhom_apply : (adj.homEquiv M₀ (SheafOfModules.unit R) hom) (1 : A) = u₁ := by
    have heq : adj.homEquiv M₀ (SheafOfModules.unit R) hom = homMap :=
      Equiv.apply_symm_apply _ _
    rw [heq]
    change (LinearMap.toSpanSingleton A ((SheafOfModules.unit R).val.obj (op T)) u₁) (1 : A) = u₁
    simp
  have hhom_inv : hom ≫ inv = 𝟙 (L.obj M₀) := by
    apply (adj.homEquiv M₀ (L.obj M₀)).injective
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    have hnat := adj.homEquiv_naturality_right hom inv
    have hev : (adj.homEquiv M₀ (L.obj M₀) (hom ≫ inv)) (1 : A) =
        inv.val.app (op T) ((adj.homEquiv M₀ (SheafOfModules.unit R) hom) (1 : A)) := by
      rw [hnat]
      rfl
    rw [hev, hhom_apply]
    have h2 : inv.val.app (op T) u₁ = ((L.obj M₀).unitHomEquiv inv).val (op T) := by
      have hsec := SheafOfModules.unitHomEquiv_comp_apply (𝟙 (SheafOfModules.unit R)) inv
      rw [Category.id_comp] at hsec
      exact congrArg (fun s => s.val (op T)) hsec.symm
    rw [h2]
    have h3 : ((L.obj M₀).unitHomEquiv inv).val (op T) = x₁ := by
      dsimp only [inv]
      rw [Equiv.apply_symm_apply]
      exact secOfTerm_val (L.obj M₀) x₁
    rw [h3]
    have h4 : adj.homEquiv M₀ (L.obj M₀) (𝟙 (L.obj M₀)) = adj.unit.app M₀ := by
      rw [adj.homEquiv_unit, CategoryTheory.Functor.map_id]
      exact Category.comp_id _
    rw [h4]
  have hinv_hom : inv ≫ hom = 𝟙 (SheafOfModules.unit R) := by
    apply (SheafOfModules.unit R).unitHomEquiv.injective
    apply sec_ext
    have hsec := SheafOfModules.unitHomEquiv_comp_apply inv hom
    rw [hsec]
    change hom.val.app (op T) (((L.obj M₀).unitHomEquiv inv).val (op T)) = u₁
    have h3 : ((L.obj M₀).unitHomEquiv inv).val (op T) = x₁ := by
      dsimp only [inv]
      rw [Equiv.apply_symm_apply]
      exact secOfTerm_val (L.obj M₀) x₁
    rw [h3]
    have hunit := adj.homEquiv_unit (X := M₀) (Y := SheafOfModules.unit R) hom
    have happ := congrArg (fun f : M₀ ⟶ _ => f (1 : A)) hunit
    change (adj.homEquiv M₀ (SheafOfModules.unit R) hom) (1 : A) =
      hom.val.app (op T) x₁ at happ
    rw [← happ, hhom_apply]
  let eUnit : L.obj M₀ ≅ SheafOfModules.unit R := ⟨hom, inv, hhom_inv, hinv_hom⟩
  exact (PreservesCoproduct.iso L (fun _ : I => M₀)).trans (Sigma.mapIso (fun _ => eUnit))

/-- Every sheaf of modules associated to an `R(T)`-module admits a global presentation. -/
theorem nonempty_presentation_associatedSheaf (M : ModuleCat.{v} (R.obj.obj (op T))) :
    Nonempty ((associatedSheafFunctor R hT).obj M).Presentation := by
  have : (associatedSheafFunctor R hT).IsLeftAdjoint :=
    (associatedSheafAdjunction R hT).isLeftAdjoint
  let A := R.obj.obj (op T)
  let M₀ : ModuleCat.{v} A := ModuleCat.of A A
  let L := associatedSheafFunctor R hT
  let freeMod : Type v → ModuleCat.{v} A := fun I => ∐ fun _ : I => M₀
  let p : freeMod M ⟶ M :=
    Sigma.desc (fun m : M => ModuleCat.ofHom (LinearMap.toSpanSingleton A M m))
  have hp : Epi p := by
    rw [ModuleCat.epi_iff_surjective]
    intro m
    refine ⟨Sigma.ι (fun _ : M => M₀) m (1 : A), ?_⟩
    have hι := Sigma.ι_comp_desc (fun m : M => ModuleCat.ofHom (LinearMap.toSpanSingleton A M m)) m
    have h1 : p (Sigma.ι (fun _ : M => M₀) m (1 : A)) =
        (LinearMap.toSpanSingleton A M m) (1 : A) :=
      congrArg (fun f : M₀ ⟶ M => f (1 : A)) hι
    rw [h1]
    simp
  let K : ModuleCat.{v} A := kernel p
  let q : freeMod K ⟶ K :=
    Sigma.desc (fun k : K => ModuleCat.ofHom (LinearMap.toSpanSingleton A K k))
  have hq : Epi q := by
    rw [ModuleCat.epi_iff_surjective]
    intro k
    refine ⟨Sigma.ι (fun _ : K => M₀) k (1 : A), ?_⟩
    have hι := Sigma.ι_comp_desc (fun k : K => ModuleCat.ofHom (LinearMap.toSpanSingleton A K k)) k
    have h1 : q (Sigma.ι (fun _ : K => M₀) k (1 : A)) =
        (LinearMap.toSpanSingleton A K k) (1 : A) :=
      congrArg (fun f : M₀ ⟶ K => f (1 : A)) hι
    rw [h1]
    simp
  let d : freeMod K ⟶ freeMod M := q ≫ kernel.ι p
  have hdp : d ≫ p = 0 := by simp [d]
  have hcok_ker : IsColimit (CokernelCofork.ofπ p (kernel.condition p)) :=
    Abelian.epiIsCokernelOfKernel (KernelFork.ofι (kernel.ι p) (kernel.condition p))
      (kernelIsKernel p)
  have hcok : IsColimit (CokernelCofork.ofπ p hdp) := by
    refine CokernelCofork.IsColimit.ofπ' p hdp (fun {W} k hk => ?_)
    have hk' : kernel.ι p ≫ k = 0 := by
      rw [← cancel_epi q, comp_zero]
      simpa [d, Category.assoc] using hk
    exact ⟨hcok_ker.desc (CokernelCofork.ofπ k hk'),
      hcok_ker.fac (CokernelCofork.ofπ k hk') WalkingParallelPair.one⟩
  have hcokL : IsColimit (CokernelCofork.ofπ (L.map p) (by rw [← L.map_comp, hdp, L.map_zero])) :=
    CokernelCofork.mapIsColimit (CokernelCofork.ofπ p hdp) hcok L
  let eK := associatedSheafFreeIso R hT K
  let eM := associatedSheafFreeIso R hT M
  let d' : SheafOfModules.free (R := R) K ⟶ SheafOfModules.free (R := R) M :=
    eK.inv ≫ L.map d ≫ eM.hom
  let p' : SheafOfModules.free (R := R) M ⟶ L.obj M := eM.inv ≫ L.map p
  have hdp' : d' ≫ p' = 0 := by
    simp only [d', p', Category.assoc, Iso.hom_inv_id_assoc, ← L.map_comp, hdp, L.map_zero,
      comp_zero]
  have hcok' : IsColimit (CokernelCofork.ofπ p' hdp') := by
    refine CokernelCofork.IsColimit.ofπ' p' hdp' (fun {W} k hk => ?_)
    have hk0 : L.map d ≫ (eM.hom ≫ k) = 0 := by
      have := congrArg (eK.hom ≫ ·) hk
      simpa [d', Category.assoc] using this
    let desc := hcokL.desc (CokernelCofork.ofπ (eM.hom ≫ k) hk0)
    refine ⟨desc, ?_⟩
    have hfac : L.map p ≫ desc = eM.hom ≫ k :=
      hcokL.fac (CokernelCofork.ofπ (eM.hom ≫ k) hk0) WalkingParallelPair.one
    calc p' ≫ desc = eM.inv ≫ (L.map p ≫ desc) := Category.assoc _ _ _
      _ = eM.inv ≫ (eM.hom ≫ k) := congrArg (eM.inv ≫ ·) hfac
      _ = k := by simp
  have hp' : Epi p' := by
    dsimp [p']
    infer_instance
  exact ⟨SheafOfModules.presentationOfIsCokernelFree d' p' hdp' hcok'⟩

/-- If the unit of `associatedSheafAdjunction` is an isomorphism, then every globally presented
sheaf of modules is isomorphic to the sheaf associated to some `R(T)`-module. -/
theorem exists_associatedSheaf_iso_of_presentation
    [IsIso (associatedSheafAdjunction R hT).unit]
    {P : SheafOfModules.{v} R} (hP : Nonempty P.Presentation) :
    ∃ M : ModuleCat.{v} (R.obj.obj (op T)),
      Nonempty ((associatedSheafFunctor R hT).obj M ≅ P) := by
  have : (associatedSheafFunctor R hT).IsLeftAdjoint :=
    (associatedSheafAdjunction R hT).isLeftAdjoint
  obtain ⟨pres⟩ := hP
  let L := associatedSheafFunctor R hT
  let hff := (associatedSheafAdjunction R hT).fullyFaithfulLOfIsIsoUnit
  let d : SheafOfModules.free (R := R) pres.relations.I ⟶
      SheafOfModules.free (R := R) pres.generators.I :=
    (SheafOfModules.freeHomEquiv _).symm pres.relations.s ≫ kernel.ι pres.generators.π
  let eR := associatedSheafFreeIso R hT pres.relations.I
  let eG := associatedSheafFreeIso R hT pres.generators.I
  let d₀ := hff.preimage (eR.hom ≫ d ≫ eG.inv)
  have hd₀ : L.map d₀ = eR.hom ≫ d ≫ eG.inv := hff.map_preimage _
  let eCok₁ : L.obj (cokernel d₀) ≅ cokernel (L.map d₀) := PreservesCokernel.iso L d₀
  let eCok₂ : cokernel (L.map d₀) ≅ cokernel d :=
    HasColimit.isoOfNatIso (parallelPairIsoMk eR eG (by simp [hd₀]) (by simp))
  exact ⟨cokernel d₀, ⟨eCok₁ ≪≫ eCok₂ ≪≫ pres.cokernelIso⟩⟩

/-- If the unit of `associatedSheafAdjunction` is an isomorphism and `associatedSheafFunctor`
preserves kernels, then the kernel of any morphism between globally presented sheaves of modules
is quasi-coherent. -/
theorem kernel_isQuasicoherent_of_associatedSheaf
    [∀ X, HasSheafify (J.over X) AddCommGrpCat.{v}]
    [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{v}]
    [IsIso (associatedSheafAdjunction R hT).unit]
    (hKer : ∀ {M N : ModuleCat.{v} (R.obj.obj (op T))} (g : M ⟶ N),
      PreservesLimit (parallelPair g 0) (associatedSheafFunctor R hT))
    {P Q : SheafOfModules.{v} R} (f : P ⟶ Q)
    (hP : Nonempty P.Presentation) (hQ : Nonempty Q.Presentation) :
    (kernel f).IsQuasicoherent := by
  have : (associatedSheafFunctor R hT).IsLeftAdjoint :=
    (associatedSheafAdjunction R hT).isLeftAdjoint
  let L := associatedSheafFunctor R hT
  let hff := (associatedSheafAdjunction R hT).fullyFaithfulLOfIsIsoUnit
  obtain ⟨M, ⟨eP⟩⟩ := exists_associatedSheaf_iso_of_presentation R hT hP
  obtain ⟨N, ⟨eQ⟩⟩ := exists_associatedSheaf_iso_of_presentation R hT hQ
  let g : M ⟶ N := hff.preimage (eP.hom ≫ f ≫ eQ.inv)
  have hg : L.map g = eP.hom ≫ f ≫ eQ.inv := hff.map_preimage _
  have : PreservesLimit (parallelPair g 0) L := hKer g
  let eK₁ : L.obj (kernel g) ≅ kernel (L.map g) := PreservesKernel.iso L g
  let eK₂ : kernel (L.map g) ≅ kernel f :=
    HasLimit.isoOfNatIso (parallelPairIsoMk eP eQ (by simp [hg]) (by simp))
  let eK : L.obj (kernel g) ≅ kernel f := eK₁ ≪≫ eK₂
  obtain ⟨presK⟩ := nonempty_presentation_associatedSheaf R hT (kernel g)
  exact isQuasicoherent_of_presentation hT (presK.ofIsIso eK.hom)

end AssociatedSheaf

section CoverGluing

variable {C : Type v} [SmallCategory C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{v}} {T : C} (hT : IsTerminal T)

/-- On a ringed site with a terminal object `T`, if `V` is an object whose unique map `V ⟶ T`
generates a covering sieve of `T`, then an isomorphism `G.over V ≅ F.over V` whose components
over any `W : C` are independent of the morphism `W ⟶ V` glues to an isomorphism `G ≅ F`. -/
theorem sheafOfModules_iso_of_cover_compatible_iso
    {V : C} (hV : Sieve.generate (Presieve.singleton (hT.from V)) ∈ J T)
    {G F : SheafOfModules.{v} R}
    (φ : G.over V ≅ F.over V)
    (hφ : ∀ (W : C) (w₁ w₂ : W ⟶ V),
      φ.hom.val.app (op (Over.mk w₁)) = φ.hom.val.app (op (Over.mk w₂))) :
    Nonempty (G ≅ F) := by
  let S : Sieve T := Sieve.generate (Presieve.singleton (hT.from V))
  have hSZ : ∀ Z : C, S.pullback (hT.from Z) ∈ J Z := fun Z => J.pullback_stable (hT.from Z) hV
  have hmem : ∀ {Z W : C} {u : W ⟶ Z}, (S.pullback (hT.from Z)) u → Nonempty (W ⟶ V) := by
    intro Z W u hu
    rcases hu with ⟨Y, a, b, hb, _⟩
    cases hb
    exact ⟨a⟩
  have map_id_apply : ∀ (A : SheafOfModules.{v} R) (W : C) (x : A.val.obj (op W)),
      A.val.map (𝟙 (op W)) x = x := by
    intro A W x
    rw [A.val.map_id]
    rfl
  have glue : ∀ {A B : SheafOfModules.{v} R} (α : A.over V ⟶ B.over V)
      (_hα : ∀ (W : C) (w₁ w₂ : W ⟶ V),
        α.val.app (op (Over.mk w₁)) = α.val.app (op (Over.mk w₂))),
      ∃ ψ : A ⟶ B, ∀ (W : C) (w : W ⟶ V),
        ψ.val.app (op W) = α.val.app (op (Over.mk w)) := by
    intro A B α hα
    have hB : Presieve.IsSheaf J (B.val.presheaf ⋙ forget AddCommGrpCat) :=
      (isSheaf_iff_isSheaf_of_type _ _).mp
        ((Presheaf.isSheaf_iff_isSheaf_forget J B.val.presheaf (forget AddCommGrpCat)).mp B.isSheaf)
    have huniq : ∀ {Z : C} (x y : B.val.obj (op Z)),
        (∀ {W : C} (u : W ⟶ Z), (S.pullback (hT.from Z)) u →
          B.val.map u.op x = B.val.map u.op y) → x = y := by
      intro Z x y hxy
      exact (hB (S.pullback (hT.from Z)) (hSZ Z)).isSeparatedFor.ext (fun W u hu => hxy u hu)
    have hex : ∀ (Z : C) (s : A.val.obj (op Z)),
        ∃ t : B.val.obj (op Z), ∀ {W : C} (u : W ⟶ Z) (w : W ⟶ V),
          B.val.map u.op t = α.val.app (op (Over.mk w)) (A.val.map u.op s) := by
      intro Z s
      let fam : Presieve.FamilyOfElements (B.val.presheaf ⋙ forget AddCommGrpCat)
          (S.pullback (hT.from Z)).arrows :=
        fun W u hu => α.val.app (op (Over.mk (hmem hu).some)) (A.val.map u.op s)
      have hfam_eq : ∀ {W : C} (u : W ⟶ Z) (hu : (S.pullback (hT.from Z)) u) (w : W ⟶ V),
          fam u hu = α.val.app (op (Over.mk w)) (A.val.map u.op s) := by
        intro W u hu w
        dsimp [fam]
        rw [hα W (hmem hu).some w]
        rfl
      have hcompat : fam.Compatible := by
        intro W₁ W₂ W₃ g₁ g₂ f₁ f₂ h₁ h₂ heq
        let w₁ : W₁ ⟶ V := (hmem h₁).some
        let w₂ : W₂ ⟶ V := (hmem h₂).some
        rw [hfam_eq f₁ h₁ w₁, hfam_eq f₂ h₂ w₂]
        have hn₁ := LinearMap.congr_fun
          (congrArg ModuleCat.Hom.hom
            (α.val.naturality (Over.homMk g₁ (rfl : g₁ ≫ w₁ = g₁ ≫ w₁) :
              Over.mk (g₁ ≫ w₁) ⟶ Over.mk w₁).op)) (A.val.map f₁.op s)
        have hn₂ := LinearMap.congr_fun
          (congrArg ModuleCat.Hom.hom
            (α.val.naturality (Over.homMk g₂ (rfl : g₂ ≫ w₂ = g₂ ≫ w₂) :
              Over.mk (g₂ ≫ w₂) ⟶ Over.mk w₂).op)) (A.val.map f₂.op s)
        change B.val.map g₁.op (α.val.app (op (Over.mk w₁)) (A.val.map f₁.op s)) =
          B.val.map g₂.op (α.val.app (op (Over.mk w₂)) (A.val.map f₂.op s))
        have h1' : B.val.map g₁.op (α.val.app (op (Over.mk w₁)) (A.val.map f₁.op s)) =
            α.val.app (op (Over.mk (g₁ ≫ w₁))) (A.val.map (g₁ ≫ f₁).op s) :=
          hn₁.symm.trans (congrArg (fun y => (α.val.app (op (Over.mk (g₁ ≫ w₁)))) y)
            (PresheafOfModules.map_comp_apply A.val f₁.op g₁.op s).symm)
        have h2' : B.val.map g₂.op (α.val.app (op (Over.mk w₂)) (A.val.map f₂.op s)) =
            α.val.app (op (Over.mk (g₂ ≫ w₂))) (A.val.map (g₂ ≫ f₂).op s) :=
          hn₂.symm.trans (congrArg (fun y => (α.val.app (op (Over.mk (g₂ ≫ w₂)))) y)
            (PresheafOfModules.map_comp_apply A.val f₂.op g₂.op s).symm)
        rw [h1', h2', heq, hα W₃ (g₁ ≫ w₁) (g₂ ≫ w₂)]
        rfl
      obtain ⟨t, ht, _⟩ := (hB (S.pullback (hT.from Z)) (hSZ Z)) fam hcompat
      refine ⟨t, fun {W} u w => ?_⟩
      have hu : (S.pullback (hT.from Z)) u :=
        ⟨V, w, hT.from V, Presieve.singleton_self _, hT.hom_ext _ _⟩
      exact (ht u hu).trans (hfam_eq u hu w)
    choose f hf using hex
    let ψ : A ⟶ B :=
      { val :=
          { app := fun Z => ModuleCat.ofHom
              { toFun := f Z.unop
                map_add' := fun x y => by
                  apply huniq
                  intro W u hu
                  obtain ⟨w⟩ := hmem hu
                  rw [map_add, hf Z.unop (x + y) u w, hf Z.unop x u w, hf Z.unop y u w, map_add]
                  exact (α.val.app (op (Over.mk w))).hom.map_add _ _
                map_smul' := fun r x => by
                  apply huniq
                  intro W u hu
                  obtain ⟨w⟩ := hmem hu
                  rw [B.val.map_smul, hf Z.unop (r • x) u w, hf Z.unop x u w, A.val.map_smul]
                  exact (α.val.app (op (Over.mk w))).hom.map_smul (R.obj.map u.op r) _ }
            naturality := fun {Z₁ Z₂} g => by
              ext x
              change f Z₂.unop (A.val.map g x) = B.val.map g (f Z₁.unop x)
              apply huniq
              intro W u hu
              obtain ⟨w⟩ := hmem hu
              have hl : B.val.map u.op (f Z₂.unop (A.val.map g x)) =
                  α.val.app (op (Over.mk w)) (A.val.map (u ≫ g.unop).op x) :=
                (hf Z₂.unop (A.val.map g x) u w).trans
                  (congrArg (fun y => (α.val.app (op (Over.mk w))) y)
                    (PresheafOfModules.map_comp_apply A.val g u.op x).symm)
              have hr : B.val.map u.op (B.val.map g (f Z₁.unop x)) =
                  α.val.app (op (Over.mk w)) (A.val.map (u ≫ g.unop).op x) :=
                (PresheafOfModules.map_comp_apply B.val g u.op (f Z₁.unop x)).symm.trans
                  (hf Z₁.unop x (u ≫ g.unop) w)
              exact hl.trans hr.symm } }
    refine ⟨ψ, fun W w => ?_⟩
    ext x
    have h1 := hf W x (𝟙 W) w
    change B.val.map (𝟙 (op W)) (f W x) =
      (α.val.app (op (Over.mk w))) (A.val.map (𝟙 (op W)) x) at h1
    rw [map_id_apply B W (f W x), map_id_apply A W x] at h1
    exact h1
  have huniqHom : ∀ {A : SheafOfModules.{v} R} (ψ₁ ψ₂ : A ⟶ A),
      (∀ (W : C) (_w : W ⟶ V), ψ₁.val.app (op W) = ψ₂.val.app (op W)) → ψ₁ = ψ₂ := by
    intro A ψ₁ ψ₂ h
    have hA : Presieve.IsSheaf J (A.val.presheaf ⋙ forget AddCommGrpCat) :=
      (isSheaf_iff_isSheaf_of_type _ _).mp
        ((Presheaf.isSheaf_iff_isSheaf_forget J A.val.presheaf (forget AddCommGrpCat)).mp A.isSheaf)
    ext Z x
    apply (hA (S.pullback (hT.from Z.unop)) (hSZ Z.unop)).isSeparatedFor.ext
    intro W u hu
    obtain ⟨w⟩ := hmem hu
    have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (ψ₁.val.naturality u.op)) x
    have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (ψ₂.val.naturality u.op)) x
    exact h1.symm.trans ((LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (h W w))
      (A.val.map u.op x)).trans h2)
  have hφ_inv : ∀ (W : C) (w₁ w₂ : W ⟶ V),
      φ.inv.val.app (op (Over.mk w₁)) = φ.inv.val.app (op (Over.mk w₂)) := by
    intro W w₁ w₂
    have h1 : φ.hom.val.app (op (Over.mk w₁)) ≫ φ.inv.val.app (op (Over.mk w₁)) = 𝟙 _ :=
      congrArg (fun k : G.over V ⟶ G.over V => k.val.app (op (Over.mk w₁))) φ.hom_inv_id
    have h2 : φ.inv.val.app (op (Over.mk w₂)) ≫ φ.hom.val.app (op (Over.mk w₂)) = 𝟙 _ :=
      congrArg (fun k : F.over V ⟶ F.over V => k.val.app (op (Over.mk w₂))) φ.inv_hom_id
    have heq := hφ W w₁ w₂
    ext x
    have ha := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h2) x
    have hb := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom heq.symm)
      (φ.inv.val.app (op (Over.mk w₂)) x)
    have hc := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1)
      (φ.inv.val.app (op (Over.mk w₂)) x)
    exact (congrArg (fun y => (φ.inv.val.app (op (Over.mk w₁))) y) (ha.symm.trans hb)).trans hc
  obtain ⟨ψ, hψ⟩ := glue φ.hom hφ
  obtain ⟨ψ', hψ'⟩ := glue φ.inv hφ_inv
  refine ⟨⟨ψ, ψ', ?_, ?_⟩⟩
  · apply huniqHom
    intro W w
    change ψ.val.app (op W) ≫ ψ'.val.app (op W) = 𝟙 _
    rw [hψ W w, hψ' W w]
    exact congrArg (fun k : G.over V ⟶ G.over V => k.val.app (op (Over.mk w))) φ.hom_inv_id
  · apply huniqHom
    intro W w
    change ψ'.val.app (op W) ≫ ψ.val.app (op W) = 𝟙 _
    rw [hψ' W w, hψ W w]
    exact congrArg (fun k : F.over V ⟶ F.over V => k.val.app (op (Over.mk w))) φ.inv_hom_id

/-- On a ringed site with a terminal object `T`, if `V` is an object whose unique map `V ⟶ T`
generates a covering sieve of `T`, a global section `s` of `Q` lifts along `p : P ⟶ Q` over `V`,
and every natural 1-cocycle of `kernel p` on pairs of morphisms into `V` is a coboundary of a
section over `V`, then `s` lifts to a global section of `P`. -/
theorem sections_lift_of_cover_lift_and_cech_vanish
    {V : C} (hV : Sieve.generate (Presieve.singleton (hT.from V)) ∈ J T)
    {P Q : SheafOfModules.{v} R} (p : P ⟶ Q)
    (s : Q.sections) (tV : P.val.obj (op V)) (htV : p.val.app (op V) tV = s.val (op V))
    (hCech : ∀ (c : ∀ (W : C) (_w₁ _w₂ : W ⟶ V), (kernel p).val.obj (op W)),
      (∀ {W' W : C} (g : W' ⟶ W) (w₁ w₂ : W ⟶ V),
        (kernel p).val.presheaf.map g.op (c W w₁ w₂) = c W' (g ≫ w₁) (g ≫ w₂)) →
      (∀ (W : C) (w₁ w₂ w₃ : W ⟶ V), c W w₁ w₂ + c W w₂ w₃ = c W w₁ w₃) →
      ∃ kV : (kernel p).val.obj (op V), ∀ (W : C) (w₁ w₂ : W ⟶ V),
        (kernel p).val.presheaf.map w₁.op kV - (kernel p).val.presheaf.map w₂.op kV = c W w₁ w₂) :
    ∃ t : P.sections, SheafOfModules.sectionsMap p t = s := by
  let S : Sieve T := Sieve.generate (Presieve.singleton (hT.from V))
  have hmem : ∀ {W : C} {u : W ⟶ T}, S u → Nonempty (W ⟶ V) := by
    intro W u hu
    rcases hu with ⟨Y, a, b, hb, _⟩
    cases hb
    exact ⟨a⟩
  have hlim : ∀ (W : C), IsLimit (KernelFork.ofι ((kernel.ι p).val.app (op W))
      (show (kernel.ι p).val.app (op W) ≫ p.val.app (op W) = 0 from
        congrArg (fun f : kernel p ⟶ Q => f.val.app (op W)) (kernel.condition p))) := fun W =>
    KernelFork.mapIsLimit (KernelFork.ofι (kernel.ι p) (kernel.condition p))
      (kernelIsKernel p) (SheafOfModules.evaluation R (op W))
  have hι_inj : ∀ (W : C) {x y : (kernel p).val.obj (op W)},
      (kernel.ι p).val.app (op W) x = (kernel.ι p).val.app (op W) y → x = y := by
    intro W x y hxy
    let RW : ModuleCat.{v} (R.obj.obj (op W)) := ModuleCat.of (R.obj.obj (op W)) (R.obj.obj (op W))
    let mx : RW ⟶ (kernel p).val.obj (op W) :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton (R.obj.obj (op W)) _ x)
    let my : RW ⟶ (kernel p).val.obj (op W) :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton (R.obj.obj (op W)) _ y)
    have hcomp : mx ≫ (kernel.ι p).val.app (op W) = my ≫ (kernel.ι p).val.app (op W) := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      change (kernel.ι p).val.app (op W) ((LinearMap.toSpanSingleton (R.obj.obj (op W)) _ x) 1) =
        (kernel.ι p).val.app (op W) ((LinearMap.toSpanSingleton (R.obj.obj (op W)) _ y) 1)
      simp [hxy]
    have hmeq : mx = my := Fork.IsLimit.hom_ext (hlim W) hcomp
    have h1 := congrArg (fun f : RW ⟶ (kernel p).val.obj (op W) => f (1 : R.obj.obj (op W))) hmeq
    change (LinearMap.toSpanSingleton (R.obj.obj (op W)) _ x) 1 =
      (LinearMap.toSpanSingleton (R.obj.obj (op W)) _ y) 1 at h1
    simpa using h1
  have hker_lift : ∀ (W : C) (x : P.val.obj (op W)), p.val.app (op W) x = 0 →
      ∃ k : (kernel p).val.obj (op W), (kernel.ι p).val.app (op W) k = x := by
    intro W x hx
    let RW : ModuleCat.{v} (R.obj.obj (op W)) := ModuleCat.of (R.obj.obj (op W)) (R.obj.obj (op W))
    let m : RW ⟶ P.val.obj (op W) :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton (R.obj.obj (op W)) _ x)
    have hm : m ≫ p.val.app (op W) = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      change p.val.app (op W) ((LinearMap.toSpanSingleton (R.obj.obj (op W)) _ x) 1) = 0
      simp [hx]
    obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' (hlim W) m hm
    refine ⟨l (1 : R.obj.obj (op W)), ?_⟩
    have h1 := congrArg (fun f : RW ⟶ P.val.obj (op W) => f (1 : R.obj.obj (op W))) hl
    change (kernel.ι p).val.app (op W) (l (1 : R.obj.obj (op W))) =
      (LinearMap.toSpanSingleton (R.obj.obj (op W)) _ x) 1 at h1
    simpa using h1
  have hp_diff : ∀ (W : C) (w₁ w₂ : W ⟶ V),
      p.val.app (op W) (P.val.presheaf.map w₁.op tV - P.val.presheaf.map w₂.op tV) = 0 := by
    intro W w₁ w₂
    have h1 : p.val.app (op W) (P.val.presheaf.map w₁.op tV) = s.val (op W) := by
      have hnat := LinearMap.congr_fun
        (congrArg ModuleCat.Hom.hom (p.val.naturality w₁.op)) tV
      exact hnat.trans ((congrArg (fun y => Q.val.map w₁.op y) htV).trans (s.property w₁.op))
    have h2 : p.val.app (op W) (P.val.presheaf.map w₂.op tV) = s.val (op W) := by
      have hnat := LinearMap.congr_fun
        (congrArg ModuleCat.Hom.hom (p.val.naturality w₂.op)) tV
      exact hnat.trans ((congrArg (fun y => Q.val.map w₂.op y) htV).trans (s.property w₂.op))
    have hsub : p.val.app (op W) (P.val.presheaf.map w₁.op tV - P.val.presheaf.map w₂.op tV) =
        p.val.app (op W) (P.val.presheaf.map w₁.op tV) -
        p.val.app (op W) (P.val.presheaf.map w₂.op tV) :=
      (p.val.app (op W)).hom.map_sub _ _
    rw [hsub, h1, h2]
    exact sub_self _
  let c : ∀ (W : C) (_w₁ _w₂ : W ⟶ V), (kernel p).val.obj (op W) :=
    fun W w₁ w₂ => (hker_lift W _ (hp_diff W w₁ w₂)).choose
  have hc : ∀ (W : C) (w₁ w₂ : W ⟶ V),
      (kernel.ι p).val.app (op W) (c W w₁ w₂) =
        P.val.presheaf.map w₁.op tV - P.val.presheaf.map w₂.op tV :=
    fun W w₁ w₂ => (hker_lift W _ (hp_diff W w₁ w₂)).choose_spec
  have hcomp_apply : ∀ {W' W : C} (g : W' ⟶ W) (w : W ⟶ V) (x : P.val.obj (op V)),
      P.val.presheaf.map g.op (P.val.presheaf.map w.op x) = P.val.presheaf.map (g ≫ w).op x := by
    intro W' W g w x
    change (P.val.presheaf.map w.op ≫ P.val.presheaf.map g.op) x = P.val.presheaf.map (g ≫ w).op x
    rw [← P.val.presheaf.map_comp]
    rfl
  have hnat : ∀ {W' W : C} (g : W' ⟶ W) (w₁ w₂ : W ⟶ V),
      (kernel p).val.presheaf.map g.op (c W w₁ w₂) = c W' (g ≫ w₁) (g ≫ w₂) := by
    intro W' W g w₁ w₂
    apply hι_inj W'
    have hn : (kernel.ι p).val.app (op W') ((kernel p).val.presheaf.map g.op (c W w₁ w₂)) =
        P.val.presheaf.map g.op ((kernel.ι p).val.app (op W) (c W w₁ w₂)) :=
      LinearMap.congr_fun
        (congrArg ModuleCat.Hom.hom ((kernel.ι p).val.naturality g.op)) (c W w₁ w₂)
    have h1 : P.val.presheaf.map g.op ((kernel.ι p).val.app (op W) (c W w₁ w₂)) =
        P.val.presheaf.map g.op (P.val.presheaf.map w₁.op tV - P.val.presheaf.map w₂.op tV) :=
      congrArg (fun y => P.val.presheaf.map g.op y) (hc W w₁ w₂)
    have h2 : P.val.presheaf.map g.op (P.val.presheaf.map w₁.op tV - P.val.presheaf.map w₂.op tV) =
        P.val.presheaf.map (g ≫ w₁).op tV - P.val.presheaf.map (g ≫ w₂).op tV := by
      rw [map_sub, hcomp_apply, hcomp_apply]
    exact hn.trans (h1.trans (h2.trans (hc W' (g ≫ w₁) (g ≫ w₂)).symm))
  have hcoc : ∀ (W : C) (w₁ w₂ w₃ : W ⟶ V), c W w₁ w₂ + c W w₂ w₃ = c W w₁ w₃ := by
    intro W w₁ w₂ w₃
    apply hι_inj W
    have hadd : (kernel.ι p).val.app (op W) (c W w₁ w₂ + c W w₂ w₃) =
        (kernel.ι p).val.app (op W) (c W w₁ w₂) + (kernel.ι p).val.app (op W) (c W w₂ w₃) :=
      (kernel.ι p).val.app (op W) |>.hom.map_add _ _
    rw [hadd, hc, hc, hc]
    change (P.val.presheaf.map w₁.op tV - P.val.presheaf.map w₂.op tV) +
      (P.val.presheaf.map w₂.op tV - P.val.presheaf.map w₃.op tV) =
      P.val.presheaf.map w₁.op tV - P.val.presheaf.map w₃.op tV
    abel
  obtain ⟨kV, hkV⟩ := hCech c hnat hcoc
  let tV' : P.val.obj (op V) := tV - (kernel.ι p).val.app (op V) kV
  have htV' : p.val.app (op V) tV' = s.val (op V) := by
    have h0 : p.val.app (op V) ((kernel.ι p).val.app (op V) kV) = 0 :=
      congrArg (fun f : kernel p ⟶ Q => f.val.app (op V) kV) (kernel.condition p)
    have hsub : p.val.app (op V) tV' =
        p.val.app (op V) tV - p.val.app (op V) ((kernel.ι p).val.app (op V) kV) :=
      map_sub _ _ _
    rw [hsub, htV, h0]
    exact sub_zero _
  have htV'_compat : ∀ (W : C) (w₁ w₂ : W ⟶ V),
      P.val.presheaf.map w₁.op tV' = P.val.presheaf.map w₂.op tV' := by
    intro W w₁ w₂
    apply sub_eq_zero.mp
    have hn₁ : (kernel.ι p).val.app (op W) ((kernel p).val.presheaf.map w₁.op kV) =
        P.val.presheaf.map w₁.op ((kernel.ι p).val.app (op V) kV) :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((kernel.ι p).val.naturality w₁.op)) kV
    have hn₂ : (kernel.ι p).val.app (op W) ((kernel p).val.presheaf.map w₂.op kV) =
        P.val.presheaf.map w₂.op ((kernel.ι p).val.app (op V) kV) :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((kernel.ι p).val.naturality w₂.op)) kV
    have h1 : P.val.presheaf.map w₁.op tV' =
        P.val.presheaf.map w₁.op tV - P.val.presheaf.map w₁.op ((kernel.ι p).val.app (op V) kV) :=
      (P.val.presheaf.map w₁.op).hom.map_sub tV ((kernel.ι p).val.app (op V) kV)
    have h2 : P.val.presheaf.map w₂.op tV' =
        P.val.presheaf.map w₂.op tV - P.val.presheaf.map w₂.op ((kernel.ι p).val.app (op V) kV) :=
      (P.val.presheaf.map w₂.op).hom.map_sub tV ((kernel.ι p).val.app (op V) kV)
    have h3 : (P.val.presheaf.map w₁.op ((kernel.ι p).val.app (op V) kV) : P.val.presheaf.obj (op W)) -
        P.val.presheaf.map w₂.op ((kernel.ι p).val.app (op V) kV) =
        P.val.presheaf.map w₁.op tV - P.val.presheaf.map w₂.op tV := by
      have hk := congrArg (fun y => (kernel.ι p).val.app (op W) y) (hkV W w₁ w₂)
      have hsubk : (kernel.ι p).val.app (op W)
          ((kernel p).val.presheaf.map w₁.op kV - (kernel p).val.presheaf.map w₂.op kV) =
          (kernel.ι p).val.app (op W) ((kernel p).val.presheaf.map w₁.op kV) -
          (kernel.ι p).val.app (op W) ((kernel p).val.presheaf.map w₂.op kV) :=
        ((kernel.ι p).val.app (op W)).hom.map_sub _ _
      exact (hn₁.symm ▸ hn₂.symm ▸ hsubk.symm.trans (hk.trans (hc W w₁ w₂)))
    rw [h1, h2]
    have h4 : (P.val.presheaf.map w₁.op tV - P.val.presheaf.map w₁.op ((kernel.ι p).val.app (op V) kV)) -
        (P.val.presheaf.map w₂.op tV - P.val.presheaf.map w₂.op ((kernel.ι p).val.app (op V) kV)) =
        (P.val.presheaf.map w₁.op tV - P.val.presheaf.map w₂.op tV) -
        (P.val.presheaf.map w₁.op ((kernel.ι p).val.app (op V) kV) -
          P.val.presheaf.map w₂.op ((kernel.ι p).val.app (op V) kV)) := by abel
    rw [h4, h3, sub_self]
  have hP : Presieve.IsSheaf J (P.val.presheaf ⋙ forget AddCommGrpCat) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      ((Presheaf.isSheaf_iff_isSheaf_forget J P.val.presheaf (forget AddCommGrpCat)).mp P.isSheaf)
  let fam : Presieve.FamilyOfElements (P.val.presheaf ⋙ forget AddCommGrpCat) S.arrows :=
    fun W u hu => P.val.presheaf.map (hmem hu).some.op tV'
  have hfam_eq : ∀ {W : C} (u : W ⟶ T) (hu : S u) (w : W ⟶ V),
      fam u hu = P.val.presheaf.map w.op tV' := by
    intro W u hu w
    exact htV'_compat W (hmem hu).some w
  have hfam_compat : fam.Compatible := by
    intro W₁ W₂ W₃ g₁ g₂ f₁ f₂ h₁ h₂ _heq
    let w₁ : W₁ ⟶ V := (hmem h₁).some
    let w₂ : W₂ ⟶ V := (hmem h₂).some
    rw [hfam_eq f₁ h₁ w₁, hfam_eq f₂ h₂ w₂]
    change P.val.presheaf.map g₁.op (P.val.presheaf.map w₁.op tV') =
      P.val.presheaf.map g₂.op (P.val.presheaf.map w₂.op tV')
    rw [hcomp_apply, hcomp_apply]
    exact htV'_compat W₃ (g₁ ≫ w₁) (g₂ ≫ w₂)
  obtain ⟨tT, htT, _⟩ := (hP S hV) fam hfam_compat
  refine ⟨SheafOfModules.sectionOfTerminal hT P tT, ?_⟩
  have hQ : Presieve.IsSheaf J (Q.val.presheaf ⋙ forget AddCommGrpCat) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      ((Presheaf.isSheaf_iff_isSheaf_forget J Q.val.presheaf (forget AddCommGrpCat)).mp Q.isSheaf)
  have hT_eq : (SheafOfModules.sectionsMap p (SheafOfModules.sectionOfTerminal hT P tT)).val (op T) =
      s.val (op T) := by
    apply (hQ S hV).isSeparatedFor.ext
    intro W u hu
    obtain ⟨w⟩ := hmem hu
    have hu_eq : u = hT.from W := hT.hom_ext u (hT.from W)
    have hsec : Q.val.presheaf.map u.op
        ((SheafOfModules.sectionsMap p (SheafOfModules.sectionOfTerminal hT P tT)).val (op T)) =
        (SheafOfModules.sectionsMap p (SheafOfModules.sectionOfTerminal hT P tT)).val (op W) :=
      (SheafOfModules.sectionsMap p (SheafOfModules.sectionOfTerminal hT P tT)).property u.op
    change Q.val.presheaf.map u.op
        ((SheafOfModules.sectionsMap p (SheafOfModules.sectionOfTerminal hT P tT)).val (op T)) =
      Q.val.presheaf.map u.op (s.val (op T))
    have hlhs : Q.val.presheaf.map u.op
        ((SheafOfModules.sectionsMap p (SheafOfModules.sectionOfTerminal hT P tT)).val (op T)) =
        p.val.app (op W) (P.val.presheaf.map u.op tT) := by
      rw [hsec]
      change p.val.app (op W) (P.val.presheaf.map (hT.from W).op tT) =
        p.val.app (op W) (P.val.presheaf.map u.op tT)
      rw [← hu_eq]
    have htTu : P.val.presheaf.map u.op tT = fam u hu := htT u hu
    rw [hlhs, htTu, hfam_eq u hu w]
    have hnat := LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom (p.val.naturality w.op)) tV'
    exact hnat.trans ((congrArg (fun y => Q.val.presheaf.map w.op y) htV').trans
      ((s.property w.op).trans (s.property u.op).symm))
  ext W
  have h1 := (SheafOfModules.sectionsMap p (SheafOfModules.sectionOfTerminal hT P tT)).property
    (hT.from W.unop).op
  have h2 := s.property (hT.from W.unop).op
  rw [← h1, ← h2, hT_eq]

end CoverGluing

end HodgeAtoms.Stack
