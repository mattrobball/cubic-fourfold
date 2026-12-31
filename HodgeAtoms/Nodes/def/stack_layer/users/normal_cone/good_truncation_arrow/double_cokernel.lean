module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.derived
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.cycle_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isGoodTruncationComparison.api

/-!
# The cokernel of a map and the good truncation of its two-term complex

A map from the cokernel of `δ` which sends the target of `δ` to its class in the homology of the
two-term complex of `δ` agrees with the identification of the cokernel of the truncated arrow of
this complex with its homology in degree one.
-/

public section

set_option autoImplicit false

universe w v u

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {A : Type u} [Category.{v} A] [hA : Abelian A] [HasDerivedCategory.{w} A]

/-- The zero morphisms of an abelian category. -/
local notation "z₀" => @Preadditive.preadditiveHasZeroMorphisms _ _ (Abelian.toPreadditive (C := A))

/-- Equal cycles have equal classes. -/
private theorem class_congr (K : CochainComplex A ℤ) {T : A} {x x' : T ⟶ K.X 1} (h : x = x')
    (hx : x ≫ K.d 1 2 = 0) (hx' : x' ≫ K.d 1 2 = 0) :
    derivedCycleClass K x hx = derivedCycleClass K x' hx' := by
  subst h
  rfl

/-- An arrow followed by the class of the inclusion of its target in its two-term complex is
zero. -/
theorem comp_derivedCycleClass_doubleInclusion (d : Arrow A) :
    d.hom ≫ derivedCycleClass ((cochainDoubleFunctor A 0).obj d) (doubleInclusion d)
      (doubleInclusion_d d) = 0 := by
  rw [comp_derivedCycleClass, derivedCycleClass_eq, cycleClass_eq,
    HomologicalComplex.liftCycles_homologyπ_eq_zero_of_boundary _ _ 2 (by simp) _
      (comp_doubleInclusion d), zero_comp]

/-- Let `e` identify `δ` with the truncated arrow of its two-term complex, by the inclusion of the
kernel on targets, and let `γ` send the target of `δ` to the image under `c` of its class in the
homology of the complex. Then `γ` is, along `e`, the identification of the cokernel of the truncated
arrow with the homology in degree one, followed by `c`. -/
theorem truncationCokernelIso_double [z' : HasZeroMorphisms A] [HasKernels A] [HasCokernels A]
    {X Y H : A} (δ : X ⟶ Y)
    (e : Arrow.mk δ ≅ (transportedGoodTruncationArrow (A := A) z₀).obj
      (@HomologicalComplex.double A _ z₀ _ X Y δ ℤ (ComplexShape.up ℤ) 0 1 (by decide)))
    (he : HEq e.inv.right (kernel.ι ((@HomologicalComplex.double A _ z' _ X Y δ ℤ
        (ComplexShape.up ℤ) 0 1 (by decide)).d 1 2) ≫
      (@HomologicalComplex.doubleXIso₁ A _ z' _ X Y δ ℤ (ComplexShape.up ℤ) 0 1 (by decide)
        (by decide)).hom))
    (c : (DerivedCategory.homologyFunctor A 1).obj (DerivedCategory.Q.obj
      (@HomologicalComplex.double A _ z₀ _ X Y δ ℤ (ComplexShape.up ℤ) 0 1 (by decide))) ⟶ H)
    (γ : cokernel δ ⟶ H)
    (hγ : cokernel.π δ ≫ γ = (derivedCycleClass (A := A) _ (doubleInclusion (Arrow.mk δ))
      (doubleInclusion_d (Arrow.mk δ)) : Y ⟶ (DerivedCategory.homologyFunctor A 1).obj
        (DerivedCategory.Q.obj (@HomologicalComplex.double A _ z₀ _ X Y δ ℤ
          (ComplexShape.up ℤ) 0 1 (by decide)))) ≫ c) :
    e.inv.right ≫ cokernel.π δ ≫ γ =
      cokernel.π ((transportedGoodTruncationArrow (A := A) z₀).obj
        (@HomologicalComplex.double A _ z₀ _ X Y δ ℤ (ComplexShape.up ℤ) 0 1 (by decide))).hom ≫
      (truncationCokernelIso
        (@HomologicalComplex.double A _ z₀ _ X Y δ ℤ (ComplexShape.up ℤ) 0 1 (by decide))).hom ≫
        c := by
  obtain rfl : z' = z₀ := Subsingleton.elim _ _
  let K : CochainComplex A ℤ :=
    HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1) δ (by decide)
  let j : K.X 1 ≅ Y := HomologicalComplex.doubleXIso₁ (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1) δ
    (by decide) (by decide)
  have he' : e.inv.right = kernel.ι (K.d 1 2) ≫ j.hom := eq_of_heq he
  have h₁ : (kernel.ι (K.d 1 2) ≫ j.hom) ≫ (derivedCycleClass K (doubleInclusion (Arrow.mk δ))
      (doubleInclusion_d (Arrow.mk δ))) =
      derivedCycleClass K (kernel.ι (K.d 1 2)) (kernel.condition (K.d 1 2)) :=
    (comp_derivedCycleClass K (kernel.ι (K.d 1 2) ≫ j.hom) (doubleInclusion (Arrow.mk δ))
      (doubleInclusion_d (Arrow.mk δ))).trans (class_congr K
        ((Category.assoc _ _ _).trans ((congrArg (kernel.ι (K.d 1 2) ≫ ·)
          (doubleXIso₁_hom_doubleInclusion (Arrow.mk δ))).trans (Category.comp_id _))) _ _)
  have h₂ := cokernel_π_truncationCokernelIso K
  rw [hγ, he']
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ c) (h₁.trans h₂.symm)).trans ?_
  exact Category.assoc _ _ _

/-- Two commuting rectangles with a common corner compare the maps at the end of a roof. -/
private theorem comp_roof {E : Type*} [Category* E] {w k k' d d' q hw hk hk' h : E}
    {pw : w ⟶ d} {cl : d ⟶ d'} {tw : d ⟶ hw} {hl : hw ⟶ hk} {lr : w ⟶ k} {pk : k ⟶ d'}
    {tk : d' ⟶ hk} {rr : w ⟶ k'} {pk' : k' ⟶ q} {cr : d ⟶ q} {tk' : q ⟶ hk'} {hr : hw ⟶ hk'}
    {i : hk ⟶ h} {m : hk' ⟶ h} (h₁ : pw ≫ cl = lr ≫ pk) (h₂ : cl ≫ tk = tw ≫ hl)
    (h₃ : pw ≫ cr = rr ≫ pk') (h₄ : cr ≫ tk' = tw ≫ hr) (h₅ : hl ≫ i = hr ≫ m) :
    lr ≫ pk ≫ tk ≫ i = rr ≫ pk' ≫ tk' ≫ m := by
  rw [← reassoc_of% h₁, reassoc_of% h₂, h₅, ← reassoc_of% h₃, reassoc_of% h₄]

/-- Let `l` and `r` be maps from a complex to the two-term complex of `δ` and to a complex `K`,
which represent an isomorphism from the first to `P` along a representation of `P` by `K`. Then a
map `γ` as above and the identification of the cokernel of the truncated arrow of `K` with the
homology of `P` in degree one agree on the target of the truncated arrow at the top of the roof. -/
theorem truncationCokernelIso_double_roof [z' : HasZeroMorphisms A] [HasKernels A] [HasCokernels A]
    {X Y : A} (δ : X ⟶ Y)
    (e : Arrow.mk δ ≅ (transportedGoodTruncationArrow (A := A) z₀).obj
      (@HomologicalComplex.double A _ z₀ _ X Y δ ℤ (ComplexShape.up ℤ) 0 1 (by decide)))
    (he : HEq e.inv.right (kernel.ι ((@HomologicalComplex.double A _ z' _ X Y δ ℤ
        (ComplexShape.up ℤ) 0 1 (by decide)).d 1 2) ≫
      (@HomologicalComplex.doubleXIso₁ A _ z' _ X Y δ ℤ (ComplexShape.up ℤ) 0 1 (by decide)
        (by decide)).hom))
    {W K : @CochainComplex A _ z₀ ℤ _ _}
    (l : W ⟶ (@HomologicalComplex.double A _ z₀ _ X Y δ ℤ (ComplexShape.up ℤ) 0 1 (by decide)))
    (r : W ⟶ K) {P : DerivedCategory A} (i : DerivedCategory.Q.obj
      (@HomologicalComplex.double A _ z₀ _ X Y δ ℤ (ComplexShape.up ℤ) 0 1 (by decide)) ≅ P)
    (m : DerivedCategory.Q.obj K ≅ P)
    (hlr : DerivedCategory.Q.map l ≫ i.hom ≫ m.inv = DerivedCategory.Q.map r)
    (γ : cokernel (Arrow.mk δ).hom ⟶ (DerivedCategory.homologyFunctor A 1).obj P)
    (hγ : cokernel.π (Arrow.mk δ).hom ≫ γ = (derivedCycleClass (A := A) _ (doubleInclusion (Arrow.mk δ))
      (doubleInclusion_d (Arrow.mk δ)) : Y ⟶ (DerivedCategory.homologyFunctor A 1).obj
        (DerivedCategory.Q.obj (@HomologicalComplex.double A _ z₀ _ X Y δ ℤ
          (ComplexShape.up ℤ) 0 1 (by decide)))) ≫
        (DerivedCategory.homologyFunctor A 1).map i.hom) :
    ((transportedGoodTruncationArrow (A := A) z₀).map l ≫ e.inv).right ≫ cokernel.π (Arrow.mk δ).hom ≫ γ =
      ((transportedGoodTruncationArrow (A := A) z₀).map r).right ≫
        cokernel.π ((transportedGoodTruncationArrow (A := A) z₀).obj K).hom ≫
          truncationCokernelMap K m := by
  have h := truncationCokernelIso_double δ e he
    ((DerivedCategory.homologyFunctor A 1).map i.hom) γ hγ
  have h₅ : (DerivedCategory.homologyFunctor A 1).map (DerivedCategory.Q.map l) ≫
      (DerivedCategory.homologyFunctor A 1).map i.hom =
      (DerivedCategory.homologyFunctor A 1).map (DerivedCategory.Q.map r) ≫
        (DerivedCategory.homologyFunctor A 1).map m.hom := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← hlr, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  rw [Arrow.comp_right, Category.assoc, truncationCokernelMap_eq]
  refine (congrArg (((transportedGoodTruncationArrow (A := A) z₀).map l).right ≫ ·) h).trans ?_
  exact comp_roof (cokernel.π_desc _ _ _) (truncationCokernelIso_naturality l)
    (cokernel.π_desc _ _ _) (truncationCokernelIso_naturality r) h₅

/-- A map out of the homology in degree one of the two-term complex of `δ`, preceded by the class of
the inclusion of the target of `δ`, factors through the cokernel of `δ`. -/
theorem exists_cokernel_desc_class [z' : HasZeroMorphisms A] [HasKernels A] [HasCokernels A]
    {X Y H : A} (δ : X ⟶ Y)
    (c : (DerivedCategory.homologyFunctor A 1).obj (DerivedCategory.Q.obj
      (@HomologicalComplex.double A _ z₀ _ X Y δ ℤ (ComplexShape.up ℤ) 0 1 (by decide))) ⟶ H) :
    ∃ γ : cokernel (Arrow.mk δ).hom ⟶ H,
      cokernel.π (Arrow.mk δ).hom ≫ γ = (derivedCycleClass (A := A) _ (doubleInclusion (Arrow.mk δ))
        (doubleInclusion_d (Arrow.mk δ)) : Y ⟶ (DerivedCategory.homologyFunctor A 1).obj
          (DerivedCategory.Q.obj (@HomologicalComplex.double A _ z₀ _ X Y δ ℤ
            (ComplexShape.up ℤ) 0 1 (by decide)))) ≫ c := by
  obtain rfl : z' = z₀ := Subsingleton.elim _ _
  refine ⟨cokernel.desc _ _ ?_, cokernel.π_desc _ _ _⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c)
    (comp_derivedCycleClass_doubleInclusion (Arrow.mk δ))).trans zero_comp)

end HodgeAtoms.Stack
